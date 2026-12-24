import DyadicGossip14

namespace DyadicGossip.OrderedGraph

variable {α : Type*}
abbrev Route (α : Type*) := List (ℕ × α)

/-- The time stamp counts edges still to come; hence a later edge has a smaller stamp. -/
def EdgeAt : List (α × α) → ℕ → α → α → Prop
  | [], _, _, _ => False
  | e :: tail, t, x, y =>
      (t = tail.length ∧ (e = (x,y) ∨ e = (y,x))) ∨ EdgeAt tail t x y

theorem edgeAt_symm {calls : List (α × α)} {t : ℕ} {x y : α} :
    EdgeAt calls t x y → EdgeAt calls t y x := by
  induction calls with
  | nil => simp [EdgeAt]
  | cons e tail ih => simp only [EdgeAt]; tauto

theorem edgeAt_lt {calls : List (α × α)} {t : ℕ} {x y : α} (h : EdgeAt calls t x y) :
    t < calls.length := by
  induction calls with
  | nil => exact h.elim
  | cons e tail ih =>
    rcases h with ⟨rfl,_⟩ | h
    · simp
    · have := ih h; simp only [List.length_cons]; omega

/-- Each step traverses the stated edge and the stamps strictly decrease. -/
def Legal (calls : List (α × α)) : α → Route α → Prop
  | _, [] => True
  | x, (t,y)::rest => x ≠ y ∧ EdgeAt calls t x y ∧
      (∀ step ∈ rest, step.1 < t) ∧ Legal calls y rest

def finish : α → Route α → α
  | x, [] => x
  | _, (_,y)::rest => finish y rest

def Simple (x : α) (r : Route α) : Prop := (x :: r.map Prod.snd).Nodup

/-- Standard goodness for strict simple paths, with empty paths included. -/
def Good (calls : List (α × α)) : Prop := ∀ x p q,
  Legal calls x p → Legal calls x q → Simple x p → Simple x q →
    finish x p = finish x q → p = q

theorem legal_lift {calls : List (α × α)} (e : α × α) (p : Route α) (x : α)
    (h : Legal calls x p) : Legal (e::calls) x p := by
  induction p generalizing x with
  | nil => trivial
  | cons v tail ih => exact ⟨h.1,Or.inr h.2.1,h.2.2.1,ih _ h.2.2.2⟩

theorem legal_prefix {calls : List (α × α)} (a b : Route α) (x : α)
    (h : Legal calls x (a++b)) : Legal calls x a := by
  induction a generalizing x with
  | nil => trivial
  | cons v tail ih => exact ⟨h.1,h.2.1,fun z hz => h.2.2.1 z (List.mem_append_left _ hz),ih _ h.2.2.2⟩

theorem finish_last (a : Route α) (x y : α) (t : ℕ) : finish x (a++[(t,y)]) = y := by
  induction a generalizing x with
  | nil => rfl
  | cons v tail ih => exact ih v.2

theorem legal_time {calls : List (α × α)} {x : α} {r : Route α} (h : Legal calls x r)
    (p : ℕ × α) (hp : p ∈ r) : p.1 < calls.length := by
  induction r generalizing x with
  | nil => simp at hp
  | cons a tail ih =>
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact edgeAt_lt h.2.1
    · exact ih h.2.2.2 hmem

/-- Goodness excludes a repeated vertex even on a walk: a return would give
  the reverse of the first edge and a later simple path with the same endpoints. -/
theorem simple_of_legal {calls : List (α × α)} (good : Good calls) (x : α) (r : Route α)
    (h : Legal calls x r) : Simple x r := by
  induction r generalizing x with
  | nil => simp [Simple]
  | cons e tail ih =>
    obtain ⟨t,y⟩ := e
    obtain ⟨ne,edge,before,rest⟩ := h
    have simple := ih y rest
    change (x :: y :: tail.map Prod.snd).Nodup
    apply List.nodup_cons.mpr
    refine ⟨?_,simple⟩
    intro mem
    rcases List.mem_cons.mp mem with head | later
    · exact ne head
    · obtain ⟨⟨s,w⟩,hw,rfl⟩ := List.mem_map.mp later
      obtain ⟨a,b,split⟩ := List.append_of_mem hw
      subst tail
      let pref := a ++ [(s,w)]
      have split' : a ++ (s,w)::b = pref ++ b := by simp [pref]
      rw [split'] at rest simple before
      have short : Simple y pref := by
        unfold Simple at *
        rw [List.map_append] at simple
        exact List.Nodup.of_append_left (l₂ := b.map Prod.snd) simple
      have edgePath : Legal calls y [(t,w)] := ⟨Ne.symm ne,edgeAt_symm edge,by simp,by trivial⟩
      have edgeSimple : Simple y [(t,w)] := by simp [Simple,Ne.symm ne]
      have same := good y [(t,w)] pref edgePath (legal_prefix _ _ _ rest) edgeSimple short
        (by simpa [pref,finish] using (finish_last a y w s).symm)
      have member : (t,w) ∈ pref := by rw [←same]; simp
      exact (Nat.lt_irrefl t) (before _ (List.mem_append_left _ member))

section ListOfWalks
variable [DecidableEq α]

/-- The traversed edge stamps and their destinations for every coin history. -/
def routes : List (α × α) → α → List (Route α)
  | [], _ => [[]]
  | (u,v)::tail, x =>
      if x = u then routes tail x ++ (routes tail v).map ((tail.length,v) :: ·)
      else if x = v then (routes tail u).map ((tail.length,u) :: ·) ++ routes tail x
      else routes tail x

omit [DecidableEq α] in
private theorem extend_legal (tail : List (α × α)) (x y : α) (e : α × α)
    (ne : x ≠ y) (edge : e = (x,y) ∨ e = (y,x)) (r : Route α) (h : Legal tail y r) :
    Legal (e::tail) x ((tail.length,y)::r) :=
  ⟨ne,Or.inl ⟨rfl,edge⟩,legal_time h,legal_lift _ _ _ h⟩

theorem routes_legal (calls : List (α × α)) (distinct : ∀ e ∈ calls, e.1 ≠ e.2)
    (x : α) (r : Route α) (mem : r ∈ routes calls x) : Legal calls x r := by
  induction calls generalizing x r with
  | nil => simp [routes] at mem; subst r; trivial
  | cons e tail ih =>
    obtain ⟨u,v⟩ := e
    have d : u ≠ v := distinct (u,v) (by simp)
    have dt (p) (hp : p ∈ tail) := distinct p (List.mem_cons_of_mem _ hp)
    by_cases a : x = u
    · subst x
      simp [routes] at mem
      rcases mem with stayed | ⟨r',hr,rfl⟩
      · exact legal_lift _ _ _ (ih dt _ _ stayed)
      · exact extend_legal _ _ _ _ d (Or.inl rfl) _ (ih dt _ _ hr)
    by_cases b : x = v
    · subst x
      simp [routes, a] at mem
      rcases mem with ⟨r',hr,rfl⟩ | stayed
      · exact extend_legal _ _ _ _ d.symm (Or.inr rfl) _ (ih dt _ _ hr)
      · exact legal_lift _ _ _ (ih dt _ _ stayed)
    · simp [routes,a,b] at mem
      exact legal_lift _ _ _ (ih dt _ _ mem)

private theorem move_disjoint (tail : List (α × α)) (dt : ∀ e ∈ tail, e.1 ≠ e.2)
    (x y : α) : (routes tail x).Disjoint ((routes tail y).map ((tail.length,y)::·)) := by
  rw [List.disjoint_left]
  intro r hr moved
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp moved
  exact (Nat.lt_irrefl _) (legal_time (routes_legal _ dt _ _ hr) (tail.length,y) (by simp))

theorem routes_nodup (calls : List (α × α)) (distinct : ∀ e ∈ calls, e.1 ≠ e.2)
    (x : α) : (routes calls x).Nodup := by
  induction calls generalizing x with
  | nil => simp [routes]
  | cons e tail ih =>
    obtain ⟨u,v⟩ := e
    have dt (p) (hp : p ∈ tail) := distinct p (List.mem_cons_of_mem _ hp)
    have nodup_move (y : α) : ((routes tail y).map ((tail.length,y)::·)).Nodup :=
      (ih dt y).map (fun a b h => (List.cons.inj h).2)
    by_cases a : x = u
    · subst x
      simp only [routes, ite_true, eq_self]
      exact List.nodup_append.mpr ⟨ih dt u,nodup_move v,fun _ ha _ hb h => (List.disjoint_left.1 (move_disjoint _ dt u v)) ha (h ▸ hb)⟩
    by_cases b : x = v
    · subst x
      simp only [routes, ite_eq_right a, eq_self, ite_true]
      exact List.nodup_append.mpr ⟨nodup_move u,ih dt v,fun _ ha _ hb h => (List.disjoint_left.1 (move_disjoint _ dt v u)) hb (h ▸ ha)⟩
    · simp [routes,a,b]
      exact ih dt x

theorem route_ends (calls : List (α × α)) (x : α) :
    (routes calls x).map (finish x) = (histories calls x).outcomes := by
  induction calls generalizing x with
  | nil => simp [routes,Tree.outcomes,finish,histories]
  | cons e tail ih =>
    obtain ⟨u,v⟩ := e
    by_cases a : x = u
    · subst x
      simp [routes,histories,Tree.outcomes,List.map_map,Function.comp_def,finish,ih]
    by_cases b : x = v
    · subst x
      simp [routes,histories,Tree.outcomes,a,List.map_map,Function.comp_def,finish,ih]
    · simp [routes,histories,a,b,ih]

/-- Simple-path goodness implies the no-duplicate endpoint hypothesis for fair histories. -/
theorem histories_nodup (calls : List (α × α)) (distinct : ∀ e ∈ calls, e.1 ≠ e.2)
    (good : Good calls) (x : α) : (histories calls x).outcomes.Nodup := by
  rw [←route_ends]
  apply List.Nodup.map_on _ (routes_nodup calls distinct x)
  intro a ha b hb same
  have pa := routes_legal _ distinct x a ha
  have pb := routes_legal _ distinct x b hb
  exact good x a b pa pb (simple_of_legal good _ _ pa) (simple_of_legal good _ _ pb) same

variable [Fintype α]

/-- The upper bound from ordinary increasing simple paths in a finite ordered graph. -/
theorem good_graph_bound (calls : List (α × α)) (distinct : ∀ e ∈ calls, e.1 ≠ e.2)
    (good : Good calls) (k : ℕ) :
    (2 * (calls.length:ℚ)) * 2^k ≤
      (Fintype.card α : ℚ) * (((k:ℚ)-1)*2^k + Fintype.card α) :=
  schedule_bound calls distinct (histories_nodup _ distinct good) k

theorem good_graph_equality (calls : List (α × α)) (distinct : ∀ e ∈ calls, e.1 ≠ e.2)
    (good : Good calls) (k : ℕ) :
    (2 * (calls.length:ℚ)) * 2^k =
      (Fintype.card α : ℚ) * (((k:ℚ)-1)*2^k + Fintype.card α) ↔
    ∀ x, (histories calls x).Balanced k ∧
      (histories calls x).outcomes.length = Fintype.card α :=
  schedule_equality calls distinct (histories_nodup _ distinct good) k

end ListOfWalks

#print axioms simple_of_legal
#print axioms histories_nodup
#print axioms good_graph_bound
#print axioms good_graph_equality

section WeakLabels
variable {β : Type*} [Preorder β]

/-- Graph adjacency, ignoring the edge's orientation in the input list. -/
def Adj (edges : List (α × α)) (x y : α) := (x,y) ∈ edges ∨ (y,x) ∈ edges

def Follows (edges : List (α × α)) : α → List α → Prop
  | _, [] => True
  | x, y::tail => Adj edges x y ∧ Follows edges y tail

def labels (w : α → α → β) : α → List α → List β
  | _, [] => []
  | x, y::tail => w x y :: labels w y tail

def lastVertex : α → List α → α
  | x, [] => x
  | _, y::tail => lastVertex y tail

/-- The ordinary path condition uses just a list of vertices and weakly increasing weights. -/
def OrdinaryPath (edges : List (α × α)) (w : α → α → β) (x : α) (tail : List α) :=
  Follows edges x tail ∧ (x::tail).Nodup ∧ (labels w x tail).Pairwise (· ≤ ·)

def GoodLabelling (edges : List (α × α)) (w : α → α → β) := ∀ x a b,
  OrdinaryPath edges w x a → OrdinaryPath edges w x b →
  lastVertex x a = lastVertex x b → a = b

/-- Each unordered edge occurs at most once. -/
def SimpleEdges (edges : List (α × α)) := edges.Pairwise (fun a b => a ≠ b ∧ a ≠ b.swap)

theorem adjacent_of_edgeAt {edges : List (α × α)} {t : ℕ} {x y : α}
    (h : EdgeAt edges t x y) : Adj edges x y := by
  induction edges with
  | nil => exact h.elim
  | cons e tail ih =>
    rcases h with ⟨_,rfl | rfl⟩ | h
    · exact Or.inl (by simp)
    · exact Or.inr (by simp)
    · rcases ih h with h | h
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · exact Or.inr (List.mem_cons_of_mem _ h)

private theorem first_absent {e : α × α} {tail : List (α × α)}
    (h : SimpleEdges (e::tail)) {x y : α} (a : e = (x,y) ∨ e = (y,x))
    (p : Adj tail x y) : False := by
  obtain ⟨hne,_⟩ := List.pairwise_cons.mp h
  rcases a with rfl | rfl <;> rcases p with m | m
  · exact (hne _ m).1 rfl
  · exact (hne _ m).2 rfl
  · exact (hne _ m).2 rfl
  · exact (hne _ m).1 rfl

theorem unique_stamp {edges : List (α × α)} (hs : SimpleEdges edges) {s t : ℕ} {x y : α}
    (a : EdgeAt edges s x y) (b : EdgeAt edges t x y) : s = t := by
  induction edges with
  | nil => exact a.elim
  | cons e tail ih =>
    rcases a with ⟨rfl,ha⟩ | a <;> rcases b with ⟨rfl,hb⟩ | b
    · rfl
    · exact (first_absent hs ha (adjacent_of_edgeAt b)).elim
    · exact (first_absent hs hb (adjacent_of_edgeAt a)).elim
    · exact ih (List.pairwise_cons.mp hs).2 a b

/-- A sorted list provides a tie-breaking order for the original weak weights. -/
theorem stamp_order (w : α → α → β) (symm : ∀ x y, w x y = w y x)
    {edges : List (α × α)} (sorted : edges.Pairwise (fun a b => w a.1 a.2 ≤ w b.1 b.2))
    {s t : ℕ} {x y u v : α} (lt : s < t) (a : EdgeAt edges t x y)
    (b : EdgeAt edges s u v) : w x y ≤ w u v := by
  induction edges with
  | nil => exact a.elim
  | cons e tail ih =>
    obtain ⟨head,rest⟩ := List.pairwise_cons.mp sorted
    rcases b with ⟨rfl,_⟩ | b
    · have h := edgeAt_lt a; simp only [List.length_cons] at h; omega
    rcases a with ⟨_,ha⟩ | a
    · rcases ha with rfl | rfl <;> rcases adjacent_of_edgeAt b with m | m
      · exact head _ m
      · simpa only [symm v u] using head _ m
      · simpa only [symm y x] using head _ m
      · simpa only [symm y x,symm v u] using head _ m
    · exact ih rest a b

omit [Preorder β] in
theorem projected_labels (w : α → α → β) {edges : List (α × α)} (x : α) (r : Route α)
    (legal : Legal edges x r) (v : β) (member : v ∈ labels w x (r.map Prod.snd)) :
    ∃ s u z, (s,z) ∈ r ∧ EdgeAt edges s u z ∧ w u z = v := by
  induction r generalizing x with
  | nil => simp [labels] at member
  | cons e tail ih =>
    obtain ⟨t,y⟩ := e
    rcases List.mem_cons.mp member with rfl | member
    · exact ⟨t,x,y,List.mem_cons_self,legal.2.1,rfl⟩
    · obtain ⟨s,u,z,h,edge,eq⟩ := ih y legal.2.2.2 member
      exact ⟨s,u,z,List.mem_cons_of_mem _ h,edge,eq⟩

theorem ordinary_of_legal (w : α → α → β) (symm : ∀ x y, w x y = w y x)
    {edges : List (α × α)} (sorted : edges.Pairwise (fun a b => w a.1 a.2 ≤ w b.1 b.2))
    (x : α) (r : Route α) (legal : Legal edges x r) (simple : Simple x r) :
    OrdinaryPath edges w x (r.map Prod.snd) := by
  induction r generalizing x with
  | nil => simp [OrdinaryPath,Follows,labels]
  | cons e tail ih =>
    obtain ⟨t,y⟩ := e
    obtain ⟨follows,_,ordered⟩ := ih y legal.2.2.2 (List.nodup_cons.mp simple).2
    refine ⟨⟨adjacent_of_edgeAt legal.2.1,follows⟩,simple,List.pairwise_cons.mpr ⟨?_,ordered⟩⟩
    intro val member
    obtain ⟨s,u,z,h,edge,rfl⟩ := projected_labels w y tail legal.2.2.2 val member
    exact stamp_order w symm sorted (legal.2.2.1 _ h) legal.2.1 edge

theorem projection_injective {edges : List (α × α)} (hs : SimpleEdges edges)
    (x : α) (p q : Route α) (hp : Legal edges x p) (hq : Legal edges x q)
    (he : p.map Prod.snd = q.map Prod.snd) : p = q := by
  induction p generalizing x q with
  | nil => cases q <;> simp_all
  | cons a tail ih =>
    obtain ⟨t,y⟩ := a
    cases q with
    | nil => simp at he
    | cons b rest =>
      obtain ⟨s,z⟩ := b
      simp only [List.map_cons,List.cons.injEq] at he
      obtain ⟨rfl,he⟩ := he
      have ht := unique_stamp hs hp.2.1 hq.2.1
      rw [ht,ih y rest hp.2.2.2 hq.2.2.2 he]

theorem project_last (x : α) (r : Route α) : lastVertex x (r.map Prod.snd) = finish x r := by
  induction r generalizing x with
  | nil => rfl
  | cons e tail ih => exact ih e.2

theorem order_refines_good (w : α → α → β) (symm : ∀ x y, w x y = w y x)
    {edges : List (α × α)} (hs : SimpleEdges edges)
    (sorted : edges.Pairwise (fun a b => w a.1 a.2 ≤ w b.1 b.2))
    (good : GoodLabelling edges w) : Good edges := by
  intro x p q hp hq sp sq ends
  apply projection_injective hs x p q hp hq
  apply good x _ _ (ordinary_of_legal w symm sorted x p hp sp)
                  (ordinary_of_legal w symm sorted x q hq sq)
  simpa only [project_last] using ends

/-- From the usual real-valued good labelling, after listing the edges by weight. -/
theorem weak_good_graph_bound [Fintype α] [DecidableEq α] (w : α → α → β)
    (symm : ∀ x y, w x y = w y x) (edges : List (α × α)) (hs : SimpleEdges edges)
    (distinct : ∀ e ∈ edges, e.1 ≠ e.2)
    (sorted : edges.Pairwise (fun a b => w a.1 a.2 ≤ w b.1 b.2))
    (good : GoodLabelling edges w) (k : ℕ) :
    (2 * (edges.length:ℚ)) * 2^k ≤
      (Fintype.card α : ℚ) * (((k:ℚ)-1)*2^k + Fintype.card α) :=
  good_graph_bound edges distinct (order_refines_good w symm hs sorted good) k

end WeakLabels

theorem follows_perm {a b : List (α × α)} (p : a.Perm b) (x : α) (path : List α) :
    Follows a x path ↔ Follows b x path := by
  induction path generalizing x with
  | nil => rfl
  | cons y tail ih => simp only [Follows,Adj,p.mem_iff,ih]

/-- The input edge list may be in any order. Sorting its weights automatically handles ties. -/
theorem ordinary_graph_bound [Fintype α] [DecidableEq α] {β : Type*} [LinearOrder β]
    (w : α → α → β) (symm : ∀ x y, w x y = w y x) (edges : List (α × α))
    (hs : SimpleEdges edges) (distinct : ∀ e ∈ edges, e.1 ≠ e.2)
    (good : GoodLabelling edges w) (k : ℕ) :
    (2 * (edges.length:ℚ)) * 2^k ≤
      (Fintype.card α : ℚ) * (((k:ℚ)-1)*2^k + Fintype.card α) := by
  let cmp := fun (a b : α × α) => decide (w a.1 a.2 ≤ w b.1 b.2)
  let ordered := edges.mergeSort cmp
  have perm : ordered.Perm edges := List.mergeSort_perm edges cmp
  have trans : ∀ a b c, cmp a b = true → cmp b c = true → cmp a c = true := by
    intro a b c
    simp only [cmp,decide_eq_true_eq]
    exact le_trans
  have total : ∀ a b, (cmp a b || cmp b a) = true := by
    intro a b
    simpa [cmp] using le_total (w a.1 a.2) (w b.1 b.2)
  have sorted : ordered.Pairwise (fun a b => w a.1 a.2 ≤ w b.1 b.2) := by
    simpa [cmp,ordered] using List.pairwise_mergeSort trans total edges
  have symEdges : ∀ {a b : α × α}, a ≠ b ∧ a ≠ b.swap → b ≠ a ∧ b ≠ a.swap := by
    rintro a b ⟨h,g⟩
    refine ⟨h.symm,?_⟩
    intro e
    apply g
    simpa using (congrArg Prod.swap e).symm
  have ordGood : GoodLabelling ordered w := by
    intro x a b pa pb ends
    exact good x a b ⟨(follows_perm perm _ _).1 pa.1,pa.2⟩
      ⟨(follows_perm perm _ _).1 pb.1,pb.2⟩ ends
  have bound := weak_good_graph_bound w symm ordered (perm.symm.pairwise hs symEdges)
    (fun p hp => distinct p (perm.mem_iff.1 hp)) sorted ordGood k
  simpa only [perm.length_eq] using bound

/-- The numerical dyadic upper bound, with k chosen from the vertex count. -/
def dyadicUpper (n : ℕ) : ℚ :=
  let k := n.log2
  (n:ℚ) * (((k:ℚ)-1)*2^k + n) / (2*2^k)

theorem edge_count_le_dyadic [Fintype α] [DecidableEq α] {β : Type*} [LinearOrder β]
    (w : α → α → β) (symm : ∀ x y, w x y = w y x) (edges : List (α × α))
    (hs : SimpleEdges edges) (distinct : ∀ e ∈ edges, e.1 ≠ e.2)
    (good : GoodLabelling edges w) : (edges.length:ℚ) ≤ dyadicUpper (Fintype.card α) := by
  unfold dyadicUpper
  apply (le_div_iff₀ (by positivity)).2
  convert ordinary_graph_bound w symm edges hs distinct good (Fintype.card α).log2 using 1
  ring

#print axioms weak_good_graph_bound
#print axioms ordinary_graph_bound
#print axioms edge_count_le_dyadic
end DyadicGossip.OrderedGraph
