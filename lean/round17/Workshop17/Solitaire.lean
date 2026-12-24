/-
  Workshop problem 13. A one-subdivision has two types of legal jumps.
  The threshold |E| - 1 characterizes Hamiltonian paths in the base graph
  when it is simple, connected, nonempty and has minimum degree at least 3.

  All counts use explicit finite enumerations. No decision procedure for
  Hamiltonicity or solitaire is assumed.
-/
import Std

namespace Workshop17.Solitaire

noncomputable section
open Classical

variable {V E : Type}

/-- Sum a natural-valued function on a list. -/
def weight {α : Type} (l : List α) (f : α → Nat) : Nat :=
  (l.map f).sum

def bit (p : Prop) : Nat := if p then 1 else 0

def count {α : Type} (l : List α) (p : α → Prop) : Nat :=
  weight l (fun x => bit (p x))

def one {α : Type} (x : α) : α → Prop := fun y => y = x
def noneAt {α : Type} : α → Prop := fun _ => False
def allAt {α : Type} : α → Prop := fun _ => True

section Counting
variable {α β : Type}

private theorem wmono {l : List α} {f g : α → Nat} (h : ∀ x, f x ≤ g x) :
    weight l f ≤ weight l g := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a t ih => simpa [weight] using Nat.add_le_add (h a) ih

private theorem wadd (l : List α) (f g : α → Nat) :
    weight l (fun x => f x + g x) = weight l f + weight l g := by
  induction l with
  | nil => simp [weight]
  | cons a t ih => simp [weight] at *; omega

private theorem wmul (l : List α) (k : Nat) (f : α → Nat) :
    weight l (fun x => k * f x) = k * weight l f := by
  induction l with
  | nil => simp [weight]
  | cons a t ih => simp [weight, Nat.mul_add] at *; omega

private theorem wswap (l : List α) (r : List β) (f : α → β → Nat) :
    weight l (fun x => weight r (f x)) = weight r (fun y => weight l (fun x => f x y)) := by
  induction l with
  | nil =>
    have hz : weight r (fun _ => 0) = 0 := by
      induction r <;> simp_all [weight]
    simpa [weight] using hz.symm
  | cons a t ih =>
    change weight r (f a) + weight t (fun x => weight r (f x)) =
      weight r (fun y => f a y + weight t (fun x => f x y))
    rw [wadd, ih]

private theorem cmono {l : List α} {p q : α → Prop} (h : ∀ x, p x → q x) :
    count l p ≤ count l q := by
  apply wmono
  intro x
  simp only [bit]
  split <;> split <;> first | omega | exact absurd (h x (by assumption)) (by assumption)

private theorem cnone (l : List α) : count l noneAt = 0 := by
  induction l <;> simp_all [count, weight, noneAt, bit]

private theorem call (l : List α) : count l allAt = l.length := by
  induction l <;> simp_all [count, weight, allAt, bit, Nat.add_comm]

private theorem cone (l : List α) (hn : l.Nodup) (x : α) (hx : x ∈ l) :
    count l (one x) = 1 := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    obtain ⟨hna, hnt⟩ := List.nodup_cons.mp hn
    by_cases he : a = x
    · subst a
      have z : count t (one x) = 0 := by
        clear hnt hx ih hn
        induction t with
        | nil => rfl
        | cons b l ih =>
          simp only [List.mem_cons, not_or] at hna
          have hb := Ne.symm hna.1
          simpa [count, weight, bit, one, hb] using ih hna.2
      simpa [count, weight, bit, one] using z
    · have ht : x ∈ t := (List.mem_cons.mp hx).resolve_left (Ne.symm he)
      simpa [count, weight, bit, one, he] using ih hnt ht

private theorem two_le {l : List α} (hn : l.Nodup) (hall : ∀ x, x ∈ l)
    {p : α → Prop} {a b : α} (ha : p a) (hb : p b) (hne : a ≠ b) :
    2 ≤ count l p := by
  have h : count l (one a) + count l (one b) ≤ count l p := by
    unfold count
    rw [← wadd]
    apply wmono
    intro x
    by_cases h : x = a
    · subst x; simp [bit, one, ha, hne]
    by_cases h' : x = b
    · subst x; simp [bit, one, hb, h]
    simp [one, bit, h, h']
  rwa [cone l hn a (hall a), cone l hn b (hall b)] at h

end Counting

/-- A finite simple graph given by incidence. Every edge has exactly two
distinct endpoints, and distinct vertices have at most one common edge. -/
structure Graph (V E : Type) where
  vs : List V
  es : List E
  vnodup : vs.Nodup
  enodup : es.Nodup
  vmem : ∀ v : V, v ∈ vs
  emem : ∀ e : E, e ∈ es
  inc : V → E → Prop
  ends : ∀ e, ∃ a b, a ≠ b ∧ ∀ x, inc x e ↔ x = a ∨ x = b
  simple : ∀ {a b e f}, a ≠ b → inc a e → inc b e → inc a f → inc b f → e = f

namespace Graph
variable (G : Graph V E)

def Adj (x y : V) : Prop := x ≠ y ∧ ∃ e, G.inc x e ∧ G.inc y e

/-- Every nonempty vertex set closed under adjacency is the whole graph. -/
def Connected : Prop :=
  (∃ _x : V, True) ∧
  ∀ p : V → Prop, (∃ x, p x) → (∀ x y, p x → G.Adj x y → p y) → ∀ y, p y

def DegreeAtLeast (k : Nat) : Prop :=
  ∀ x : V, k ≤ count G.es (G.inc x)

def Independent (p : V → Prop) (h : E → Prop) : Prop :=
  ∀ x e, p x → G.inc x e → h e

private theorem other {x : V} {e : E} (hx : G.inc x e) :
    ∃ y, x ≠ y ∧ G.inc y e := by
  obtain ⟨a,b,hab,H⟩ := G.ends e
  rcases (H x).mp hx with rfl|rfl
  · exact ⟨b, hab, (H b).mpr (.inr rfl)⟩
  · exact ⟨a, Ne.symm hab, (H a).mpr (.inl rfl)⟩

private theorem ends_unique {x y z : V} {e : E}
    (hx : G.inc x e) (hy : G.inc y e) (hz : G.inc z e)
    (hxy : x ≠ y) (hxz : x ≠ z) : y = z := by
  obtain ⟨a,b,_,H⟩ := G.ends e
  rw [H] at hx hy hz
  grind

private theorem incident (deg : G.DegreeAtLeast 2) (x : V) :
    ∃ e, G.inc x e := by
  apply Classical.byContradiction
  intro h
  have z : count G.es (G.inc x) ≤ count G.es noneAt :=
    cmono fun e he => h ⟨e,he⟩
  rw [cnone] at z
  have := deg x
  omega

private theorem spare (deg : G.DegreeAtLeast 2) (x : V) (e : E) :
    ∃ f, G.inc x f ∧ f ≠ e := by
  apply Classical.byContradiction
  intro h
  have z : count G.es (G.inc x) ≤ count G.es (one e) := by
    apply cmono
    intro f hf
    exact Classical.byContradiction fun hne => h ⟨f,hf,hne⟩
  rw [cone _ G.enodup e (G.emem e)] at z
  have := deg x
  omega

private theorem avoid (deg : G.DegreeAtLeast 2) {x y : V} (hne : x ≠ y) :
    ∃ e, G.inc x e ∧ ¬G.inc y e := by
  obtain ⟨e, he⟩ := G.incident deg x
  by_cases h : G.inc y e
  · obtain ⟨f, hf, hfe⟩ := G.spare deg x e
    exact ⟨f, hf, fun hy => hfe (G.simple hne hf hy he h)⟩
  · exact ⟨e, he, h⟩

private theorem at_most_two (e : E) :
    count G.vs (fun x => G.inc x e) ≤ 2 := by
  obtain ⟨a,b,_,H⟩ := G.ends e
  have h : count G.vs (fun x => G.inc x e) ≤
      count G.vs (one a) + count G.vs (one b) := by
    unfold count
    rw [← wadd]
    apply wmono
    intro x
    simp only [H, one, bit]
    grind
  rwa [cone _ G.vnodup a (G.vmem a), cone _ G.vnodup b (G.vmem b)] at h

/-- Count incidence pairs between occupied old vertices and empty
subdivision vertices in two ways. -/
private theorem double_count (deg : G.DegreeAtLeast 3) {p h} (hi : G.Independent p h) :
    3 * count G.vs p ≤ 2 * count G.es h := by
  let F := fun x e => bit (p x ∧ G.inc x e)
  unfold count
  rw [← wmul, ← wmul]
  refine Nat.le_trans (m := weight G.vs (fun x => weight G.es (F x))) ?_ ?_
  · apply wmono
    intro x
    by_cases hx : p x
    · simpa [F,hx,bit,count] using deg x
    · simp [hx,bit]
  · rw [wswap]
    apply wmono
    intro e
    by_cases he : h e
    · simp only [bit,he,ite_true,Nat.mul_one]
      exact Nat.le_trans (cmono (p := fun x => p x ∧ G.inc x e) (fun _ h => h.2))
        (G.at_most_two e)
    · have hz : count G.vs (fun x => p x ∧ G.inc x e) ≤ count G.vs noneAt :=
        cmono fun x hx => he (hi x e hx.1 hx.2)
      rw [cnone] at hz
      exact Nat.le_trans hz (Nat.zero_le _)

/-- Simplicity rules out the two small equality cases in double counting.
Every independent set of size at least m - 1 lives entirely in Y. -/
theorem independent_near_max (deg : G.DegreeAtLeast 3) {p h}
    (hi : G.Independent p h) (size : count G.es h ≤ count G.vs p + 1) :
    p = noneAt := by
  have hdc := G.double_count deg hi
  funext x
  apply propext
  refine ⟨fun hx => ?_, False.elim⟩
  have d := deg x
  have hxle : count G.es (G.inc x) ≤ count G.es h := cmono (hi x · hx)
  have exists2 : ∃ y, p y ∧ y ≠ x := by
    apply Classical.byContradiction
    intro H
    have lub : count G.vs p ≤ count G.vs (one x) := by
      apply cmono
      intro y hy
      exact Classical.byContradiction fun hne => H ⟨y,hy,hne⟩
    rw [cone _ G.vnodup x (G.vmem x)] at lub
    omega
  obtain ⟨y,hy,hyx⟩ := exists2
  obtain ⟨e,hey,hex⟩ := G.avoid (fun u => Nat.le_trans (by decide) (deg u)) hyx
  have he := hi y e hy hey
  have lb : count G.es (G.inc x) + count G.es (one e) ≤ count G.es h := by
    unfold count
    rw [← wadd]
    apply wmono
    intro f
    by_cases fe : f = e
    · subst f; simp [hex,bit,one,he]
    · by_cases hf : G.inc x f
      · simp [bit,one,fe,hf,hi x f hx hf]
      · simp [bit,one,fe,hf]
  rw [cone _ G.enodup e (G.emem e)] at lb
  change False
  omega

/-! ## Jumps and terminal positions

In a position (p,h), p marks pegs on old vertices, h marks holes on
subdivision vertices. Thus exactly one of the following two constructors
applies to the *type* of any oriented three-vertex jump in the subdivision.
The occupancy hypotheses force different endpoints.
-/

inductive Jump : (V → Prop) → (E → Prop) → (V → Prop) → (E → Prop) → Prop where
  | a {p : V → Prop} {h : E → Prop} {x z e} :
      G.inc x e → G.inc z e → p x → ¬h e → ¬p z →
      Jump p h (fun u => (p u ∧ u ≠ x) ∨ u = z) (fun g => h g ∨ g = e)
  | b {p : V → Prop} {h : E → Prop} {x e f} :
      G.inc x f → G.inc x e → ¬h f → p x → h e →
      Jump p h (fun u => p u ∧ u ≠ x) (fun g => (h g ∧ g ≠ e) ∨ g = f)

inductive Play : (V → Prop) → (E → Prop) → (V → Prop) → (E → Prop) → Prop where
  | done {p h} : Play p h p h
  | step {p h q j r k} : G.Jump p h q j → Play q j r k → Play p h r k

def Terminal (p : V → Prop) (h : E → Prop) : Prop :=
  ∀ q j, ¬G.Jump p h q j

def Start (p : V → Prop) (h : E → Prop) : Prop :=
  (∃ x : V, p = (fun u => u ≠ x) ∧ h = noneAt) ∨
  (∃ e : E, p = allAt ∧ h = one e)

def pegs (p : V → Prop) (h : E → Prop) : Nat :=
  count G.vs p + (G.es.length - count G.es h)

def Attains (k : Nat) : Prop :=
  ∃ p h q j, Start p h ∧ G.Play p h q j ∧ G.Terminal q j ∧ G.pegs q j = k

theorem terminal_of_independent {p h} (hi : G.Independent p h) :
    G.Terminal p h := by
  intro q j mv
  cases mv with
  | a hx _ px he _ => exact he (hi _ _ px hx)
  | b hx _ hf px _ => exact hf (hi _ _ px hx)

theorem independent_of_terminal (conn : G.Connected) {p h}
    (t : G.Terminal p h) (hole : (∃ x, ¬p x) ∨ (∃ e, h e)) :
    G.Independent p h := by
  intro x e px hxe
  apply Classical.byContradiction
  intro he
  let P := fun u => p u ∧ ∃ f, G.inc u f ∧ ¬h f
  have full : ∀ u, P u → ∀ f, G.inc u f → ¬h f := by
    rintro u ⟨pu, f, huf, nf⟩ g hug hg
    exact t _ _ (.b huf hug nf pu hg)
  have closure : ∀ u v, P u → G.Adj u v → P v := by
    rintro u v hu ⟨_, f, huf, hvf⟩
    have nf := full u hu f huf
    exact ⟨Classical.byContradiction (fun nv => t _ _ (.a huf hvf hu.1 nf nv)),
      f, hvf, nf⟩
  have all := conn.2 P ⟨x, px, e, hxe, he⟩ closure
  rcases hole with ⟨u, hu⟩|⟨f, hf⟩
  · exact hu (all u).1
  · obtain ⟨u,_,_,hu⟩ := G.ends f
    exact full u (all u) f ((hu u).mpr (.inl rfl)) hf

theorem independent_of_finished (conn : G.Connected) {p h q j}
    (start : Start p h) (play : G.Play p h q j) (t : G.Terminal q j) :
    G.Independent q j := by
  apply G.independent_of_terminal conn t
  have init : (∃ x, ¬p x) ∨ (∃ e, h e) := by
    rcases start with ⟨x,rfl,rfl⟩|⟨e,rfl,rfl⟩
    · exact .inl ⟨x, fun nx => nx rfl⟩
    · exact .inr ⟨e,rfl⟩
  clear t start
  induction play with
  | done => exact init
  | step move _ ih =>
    apply ih
    right
    cases move with
    | a => exact ⟨_, .inr rfl⟩
    | b => exact ⟨_, .inr rfl⟩

/-- The number of holes in Y never decreases. -/
theorem holes_mono {p h q j} (play : G.Play p h q j) :
    count G.es h ≤ count G.es j := by
  induction play with
  | done => exact Nat.le_refl _
  | @step p h q j _ _ move _ ih =>
    refine Nat.le_trans ?_ ih
    cases move with
    | a => exact cmono (fun _ hx => .inl hx)
    | @b x e f _ _ hf _ he =>
      have hswap : count G.es h + count G.es (one f) ≤
          count G.es (fun g => (h g ∧ g ≠ e) ∨ g = f) + count G.es (one e) := by
        unfold count
        rw [← wadd, ← wadd]
        apply wmono
        intro g
        simp only [bit, one]
        grind
      rw [cone _ G.enodup f (G.emem f), cone _ G.enodup e (G.emem e)] at hswap
      exact Nat.le_of_add_le_add_right hswap

/-! ## Extracting and playing a path

A thread is an alternating list of old vertices and edges. Its two
boundary edges are included in the data. Successive edges must differ,
but the very first and very last edge are allowed to coincide.
-/

def Walk : List V → Prop
  | [] => True
  | x :: l => (∀ y s, l = y :: s → G.Adj x y) ∧ Walk l

def Hamiltonian : Prop :=
  ∃ l : List V, l.Nodup ∧ (∀ x, x ∈ l) ∧ G.Walk l

def Thread (e f : E) : List V → Prop
  | [] => e = f
  | x :: l => ∃ g, G.inc x e ∧ G.inc x g ∧ g ≠ e ∧ Thread g f l

private theorem thread_entry {x l e f} (th : G.Thread e f (x :: l)) :
    G.inc x e := by
  rw [Thread] at th
  exact th.choose_spec.1

private theorem thread_walk {l : List V} {e f} (nd : l.Nodup) (th : G.Thread e f l) :
    G.Walk l := by
  induction l generalizing e with
  | nil => trivial
  | cons x l ih =>
    rw [Thread] at th
    obtain ⟨g,_,hx,_,tail⟩ := th
    obtain ⟨hne,nd⟩ := List.nodup_cons.mp nd
    rw [Walk]
    refine ⟨?_, ih nd tail⟩
    rintro y t rfl
    exact ⟨fun he => hne (List.mem_cons.mpr (.inl he)), g, hx, G.thread_entry tail⟩

private theorem marker_update {α : Type} (e f : α) :
    (fun g => (one e g ∧ g ≠ e) ∨ g = f) = one f := by
  funext g
  simp [one]

private theorem extractAux {p h q j} (play : G.Play p h q j)
    (empty : q = noneAt) (few : count G.es j ≤ 1) {e : E} (entry : h = one e) :
    ∃ f l, j = one f ∧ l.Nodup ∧ (∀ x, x ∈ l ↔ p x) ∧ G.Thread e f l := by
  induction play generalizing e with
  | done =>
    subst_vars
    exact ⟨e, [], rfl, .nil, by simp [noneAt], rfl⟩
  | @step p h r k q j mv rest ih =>
    subst h
    cases mv with
    | @a x z f _ _ _ hf _ =>
      have lb : 2 ≤ count G.es (fun g => one e g ∨ g = f) :=
        two_le G.enodup G.emem (.inr (rfl : f = f)) (.inl (rfl : one e e)) hf
      have := G.holes_mono rest
      omega
    | @b x g f hxf hxg hf px hg =>
      change g = e at hg
      subst g
      obtain ⟨f',l,hj,nd,mem,th⟩ := ih empty few (marker_update e f)
      refine ⟨f',x::l,hj,List.nodup_cons.mpr ⟨?_,nd⟩,?_,?_⟩
      · simp [mem]
      · intro y
        rw [List.mem_cons,mem]
        grind
      · rw [Thread]
        exact ⟨f,hxg,hxf,hf,th⟩

private theorem playAux {l : List V} {p : V → Prop} {e f}
    (nd : l.Nodup) (mem : ∀ x, x ∈ l ↔ p x) (th : G.Thread e f l) :
    G.Play p (one e) noneAt (one f) := by
  induction l generalizing p e with
  | nil =>
    change e = f at th
    have emp : p = noneAt := by funext x; simp [← mem,noneAt]
    rw [th,emp]
    exact .done
  | cons x l ih =>
    rw [Thread] at th
    obtain ⟨g, hx, hg, ne, tail⟩ := th
    obtain ⟨hne,nd⟩ := List.nodup_cons.mp nd
    refine .step (.b hg hx ne ((mem x).mp (List.mem_cons_self ..)) rfl) ?_
    rw [marker_update]
    apply ih nd _ tail
    intro u
    rw [← mem, List.mem_cons]
    grind

/-- No connectivity or minimum degree assumption: the exact criterion
for plays from a prescribed edge hole to a prescribed near-full Y set. -/
theorem edge_holes_iff (e f : E) :
    G.Play allAt (one e) noneAt (one f) ↔
      ∃ l : List V, l.Nodup ∧ (∀ x, x ∈ l) ∧ G.Thread e f l := by
  constructor
  · intro play
    have he : count G.es (one f) ≤ 1 := by simp [cone _ G.enodup f (G.emem f)]
    obtain ⟨g,l,h,nd,mem,th⟩ := G.extractAux play rfl he rfl
    have fg : f = g := (congrFun h f).mp rfl
    subst g
    exact ⟨l,nd,fun x => (mem x).mpr trivial,th⟩
  · rintro ⟨l,nd,all,th⟩
    exact G.playAux nd (fun x => iff_of_true (all x) trivial) th

/-- If a play from either class of initial hole clears X while leaving
at most one hole in Y, read off a Hamiltonian path in the base graph. -/
theorem extract_hamiltonian {p h j}
    (start : Start p h) (play : G.Play p h noneAt j)
    (few : count G.es j ≤ 1) (nontriv : ∀ x : V, ∃ y, y ≠ x) :
    G.Hamiltonian ∧ ∃ f, j = one f := by
  rcases start with ⟨z,rfl,rfl⟩|⟨e,rfl,rfl⟩
  · generalize hp : (noneAt : V → Prop) = q at play
    cases play with
    | done =>
      obtain ⟨w,hw⟩ := nontriv z
      exact False.elim ((congrFun hp w).mpr hw)
    | step mv rest =>
      cases mv with
      | @a x w e hx hw px _ nw =>
        have wz : w = z := Classical.byContradiction nw
        subst w
        have eh : (fun g => noneAt g ∨ g = e) = one e := by funext g; simp [noneAt,one]
        obtain ⟨f,l,hj,nd,mem,th⟩ := G.extractAux rest hp.symm few eh
        have mem' : ∀ u, u ∈ l ↔ u ≠ x := by
          intro u
          rw [mem]
          grind
        refine ⟨⟨x::l, List.nodup_cons.mpr ⟨?_,nd⟩,?_,?_⟩,f,hj⟩
        · simp [mem']
        · intro u
          rw [List.mem_cons,mem']
          exact Classical.em _
        · rw [Walk]
          refine ⟨?_,G.thread_walk nd th⟩
          rintro y t rfl
          exact ⟨Ne.symm ((mem' y).mp (List.mem_cons_self ..)),e,hx,G.thread_entry th⟩
      | b _ _ _ _ impossible => exact False.elim impossible
  · obtain ⟨f,l,hj,nd,mem,th⟩ := G.extractAux play rfl few rfl
    exact ⟨⟨l,nd,fun x => (mem x).mpr trivial,G.thread_walk nd th⟩,f,hj⟩

/-- Choose the edge into the head of the list, distinct from the first
path edge. In the inductive step the preceding vertex witnesses this. -/
private theorem threadFrom (deg : G.DegreeAtLeast 2)
    {x : V} {l : List V} {e : E}
    (nd : (x :: l).Nodup) (walk : G.Walk (x :: l))
    (entry : G.inc x e) (free : ∀ y t, l = y :: t → ¬G.inc y e) :
    ∃ f, G.Thread e f (x :: l) := by
  induction l generalizing x e with
  | nil =>
    obtain ⟨g,hg,ne⟩ := G.spare deg x e
    exact ⟨g,g,entry,hg,ne,rfl⟩
  | cons y t ih =>
    rw [Walk] at walk
    obtain ⟨hxy,g,hxg,hyg⟩ := walk.1 y t rfl
    obtain ⟨nmem,nd⟩ := List.nodup_cons.mp nd
    have avoid : ∀ z s, t = z :: s → ¬G.inc z g := by
      rintro z s rfl hzg
      have hyz : y ≠ z :=
        fun h => (List.nodup_cons.mp nd).1 (List.mem_cons.mpr (.inl h))
      have hxz : x ≠ z :=
        fun h => nmem (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl h))))
      exact hyz (G.ends_unique hxg hyg hzg hxy hxz)
    obtain ⟨f,th⟩ := ih nd walk.2 hyg avoid
    refine ⟨f,g,entry,hxg,?_,th⟩
    intro h
    exact free y t rfl (h ▸ hyg)

/-- Minimum degree two already suffices in the constructive direction. -/
theorem play_of_hamiltonian (deg : G.DegreeAtLeast 2) (ne : ∃ _x : V, True)
    (hp : G.Hamiltonian) :
    ∃ e f, G.Play allAt (one e) noneAt (one f) := by
  obtain ⟨l,nd,all,walk⟩ := hp
  cases l with
  | nil =>
    obtain ⟨x,_⟩ := ne
    exact False.elim (List.not_mem_nil (all x))
  | cons x l =>
    have start : ∃ e, G.inc x e ∧ ∀ y t, l = y :: t → ¬G.inc y e := by
      cases l with
      | nil =>
        obtain ⟨e,he⟩ := G.incident deg x
        exact ⟨e,he,by simp⟩
      | cons y t =>
        have hxy : x ≠ y :=
          fun h => (List.nodup_cons.mp nd).1 (List.mem_cons.mpr (.inl h))
        obtain ⟨e,he,nye⟩ := G.avoid deg hxy
        exact ⟨e,he,by simpa using nye⟩
    obtain ⟨e,he,free⟩ := start
    obtain ⟨f,th⟩ := G.threadFrom deg nd walk he free
    exact ⟨e,f,(G.edge_holes_iff e f).mpr ⟨x::l,nd,all,th⟩⟩

private theorem nontrivial (deg : G.DegreeAtLeast 2) :
    ∀ x : V, ∃ y, y ≠ x := by
  intro x
  obtain ⟨e,he⟩ := G.incident deg x
  obtain ⟨y,hxy,_⟩ := G.other he
  exact ⟨y,Ne.symm hxy⟩

private theorem count_le {α : Type} (l : List α) (p : α → Prop) : count l p ≤ l.length := by
  rw [← call l]
  exact cmono (fun _ _ => trivial)

/-- The independence number of the subdivision is the number of edges
of the base graph. This statement also witnesses an optimum. -/
theorem independence_number (deg : G.DegreeAtLeast 3) :
    (∀ p h, G.Independent p h → G.pegs p h ≤ G.es.length) ∧
    (∃ p h, G.Independent p h ∧ G.pegs p h = G.es.length) := by
  constructor
  · intro p h hi
    have := G.double_count deg hi
    have := count_le G.es h
    unfold pegs
    omega
  · exact ⟨noneAt,noneAt,fun _ _ hx _ => False.elim hx, by simp [pegs,cnone]⟩

/-- A near-maximum play necessarily attains exactly m - 1.
In particular its sole missing edge and Hamiltonian path are certified
by the move rules, even if its initial hole was an old vertex. -/
theorem classify_play (conn : G.Connected) (deg : G.DegreeAtLeast 3)
    {p h q j} (start : Start p h) (play : G.Play p h q j)
    (term : G.Terminal q j) (near : G.es.length - 1 ≤ G.pegs q j) :
    q = noneAt ∧ (∃ f, j = one f) ∧ G.pegs q j = G.es.length - 1 ∧ G.Hamiltonian := by
  have hi := G.independent_of_finished conn start play term
  have size : count G.es j ≤ count G.vs q + 1 := by
    have := count_le G.es j
    unfold pegs at near
    omega
  have eq := G.independent_near_max deg hi size
  subst q
  rw [cnone] at size
  obtain ⟨ham,f,hf⟩ := G.extract_hamiltonian start play size
    (G.nontrivial (fun u => Nat.le_trans (by decide) (deg u)))
  refine ⟨rfl, ⟨f,hf⟩, ?_, ham⟩
  rw [hf,pegs,cnone,cone _ G.enodup f (G.emem f),Nat.zero_add]

theorem upper_bound (conn : G.Connected) (deg : G.DegreeAtLeast 3)
    {k} (hk : G.Attains k) : k ≤ G.es.length - 1 := by
  obtain ⟨p,h,q,j,start,play,term,rfl⟩ := hk
  by_cases near : G.es.length - 1 ≤ G.pegs q j
  · have := (G.classify_play conn deg start play term near).2.2.1
    omega
  · omega

theorem threshold_iff (conn : G.Connected) (deg : G.DegreeAtLeast 3) :
    G.Attains (G.es.length - 1) ↔ G.Hamiltonian := by
  constructor
  · rintro ⟨p,h,q,j,start,play,term,hk⟩
    exact (G.classify_play conn deg start play term (by omega)).2.2.2
  · intro ham
    obtain ⟨e,f,play⟩ := G.play_of_hamiltonian
      (fun u => Nat.le_trans (by decide) (deg u)) conn.1 ham
    refine ⟨allAt,one e,noneAt,one f,.inr ⟨e,rfl,rfl⟩,play,?_,?_⟩
    · exact G.terminal_of_independent (fun _ _ h _ => False.elim h)
    · rw [pegs,cnone,cone _ G.enodup f (G.emem f),Nat.zero_add]

/-- "The fool's solitaire number is k" expressed by attainability and
the universal upper bound, avoiding a separate maximization algorithm. -/
def Optimal (k : Nat) : Prop := G.Attains k ∧ ∀ j, G.Attains j → j ≤ k

/-- Theorem 3, including the upper bound in the non-Hamiltonian case. -/
theorem theorem3 (conn : G.Connected) (deg : G.DegreeAtLeast 3) :
    (∀ k, G.Attains k → k ≤ G.es.length - 1) ∧
    (G.Optimal (G.es.length - 1) ↔ G.Hamiltonian) := by
  have upper : ∀ k, G.Attains k → k ≤ G.es.length - 1 := fun _ h => G.upper_bound conn deg h
  exact ⟨upper,fun h => (G.threshold_iff conn deg).mp h.1,
    fun h => ⟨(G.threshold_iff conn deg).mpr h,upper⟩⟩



/-! ## Closing the path through a prescribed edge -/

/-- Cutting e on a Hamiltonian cycle gives the displayed Hamiltonian path.
There must be at least one vertex between the endpoints. -/
def CycleThrough (e : E) : Prop :=
  ∃ (x y : V) (mid : List V), mid ≠ [] ∧ G.inc x e ∧ G.inc y e ∧
    (x :: (mid ++ [y])).Nodup ∧ (∀ u, u ∈ x :: (mid ++ [y])) ∧
    G.Walk (x :: (mid ++ [y]))

private theorem thread_exit {l : List V} {x e f}
    (th : G.Thread e f (l ++ [x])) : G.inc x f := by
  induction l generalizing e with
  | nil =>
    obtain ⟨g,_,hg,_,tail⟩ := th
    change g = f at tail
    exact tail ▸ hg
  | cons a l ih =>
    obtain ⟨g,_,_,_,tail⟩ := th
    exact ih tail

private theorem thread_closed {mid : List V} {x y e f}
    (nd : (x :: (mid ++ [y])).Nodup) (walk : G.Walk (x :: (mid ++ [y])))
    (entry : G.inc x e) (exit : G.inc y f)
    (free : ∀ z l, mid ++ [y] = z :: l → ¬G.inc z e)
    (last : mid = [] → ¬G.inc x f) (avoid : ∀ z ∈ mid, ¬G.inc z f) :
    G.Thread e f (x :: (mid ++ [y])) := by
  induction mid generalizing x e with
  | nil =>
    have adj : G.Adj x y := walk.1 y [] rfl
    obtain ⟨_,g,hxg,hyg⟩ := adj
    exact ⟨g,entry,hxg,fun h => free y [] rfl (h ▸ hyg),
      f,hyg,exit,fun h => last rfl (h ▸ hxg),rfl⟩
  | cons a l ih =>
    have adj : G.Adj x a := walk.1 a (l ++ [y]) rfl
    obtain ⟨hxa,g,hxg,hag⟩ := adj
    refine ⟨g,entry,hxg,fun h => free a _ rfl (h ▸ hag),?_⟩
    have ht : (x :: a :: (l ++ [y])).Nodup := nd
    obtain ⟨nx,nd'⟩ := List.nodup_cons.mp ht
    apply ih nd' walk.2 hag
    · intro z s hs hz
      rw [hs] at nx nd'
      have haz : a ≠ z :=
        fun h => (List.nodup_cons.mp nd').1 (List.mem_cons.mpr (.inl h))
      have hxz : x ≠ z :=
        fun h => nx (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl h))))
      exact haz (G.ends_unique hxg hag hz hxa hxz)
    · exact fun _ => avoid a (List.mem_cons_self ..)
    · exact fun z hz => avoid z (List.mem_cons.mpr (.inr hz))

/-- Corollary 4. No connectivity or degree assumption is needed. -/
theorem corollary4 (n : 3 ≤ G.vs.length) (e : E) :
    G.Play allAt (one e) noneAt (one e) ↔ G.CycleThrough e := by
  rw [G.edge_holes_iff]
  constructor
  · rintro ⟨l,nd,all,th⟩
    have len := G.vnodup.length_le_of_subset (l₂ := l) (fun {a} _ => all a)
    cases l with
    | nil => change G.vs.length ≤ 0 at len; omega
    | cons x l =>
      rcases List.eq_nil_or_concat l with rfl|⟨mid,y,h⟩
      · simp at len; omega
      rw [List.concat_eq_append] at h
      subst l
      refine ⟨x,y,mid,?_,G.thread_entry th,G.thread_exit (l := x :: mid) th,nd,all,
        G.thread_walk nd th⟩
      intro h
      subst mid
      simp at len
      omega
  · rintro ⟨x,y,mid,nm,entry,exit,nd,all,walk⟩
    have noinc : ∀ z ∈ mid, ¬ G.inc z e := by
      intro z hz hzinc
      obtain ⟨nx,tail⟩ := List.nodup_cons.mp nd
      have xy : x ≠ y := by
        intro h
        subst x
        exact nx List.mem_concat_self
      have xz : x ≠ z := fun h => nx (h.symm ▸ List.mem_append_left [y] hz)
      have yz := G.ends_unique entry exit hzinc xy xz
      have dis := (List.nodup_append.mp tail).2.2
      exact dis z hz y (by simp) yz.symm
    refine ⟨x :: (mid ++ [y]),nd,all,G.thread_closed nd walk entry exit ?_ ?_ noinc⟩
    · intro z s h
      apply noinc
      cases mid with
      | nil => exact False.elim (nm rfl)
      | cons a t =>
        simp only [List.cons_append,List.cons.injEq] at h
        exact List.mem_cons.mpr (.inl h.1.symm)
    · exact fun h => False.elim (nm h)



/-! ## Check against the ordinary three-vertex formulation -/

/-- Vertices of the subdivision are the disjoint union V ⊕ E. -/
def link : V ⊕ E → V ⊕ E → Prop
  | .inl x, .inr e => G.inc x e
  | .inr e, .inl x => G.inc x e
  | _, _ => False

def occupied (p : V → Prop) (h : E → Prop) : V ⊕ E → Prop
  | .inl x => p x
  | .inr e => ¬ h e

/-- Choose an oriented two-edge path occupied at its first two vertices
and empty at the last. Toggle just these three vertices. -/
def OrdinaryJump (p : V → Prop) (h : E → Prop) (q : V → Prop) (j : E → Prop) : Prop :=
  ∃ a b c : V ⊕ E, G.link a b ∧ G.link b c ∧
    occupied p h a ∧ occupied p h b ∧ ¬occupied p h c ∧
    ∀ u, occupied q j u ↔ u = c ∨ (occupied p h u ∧ u ≠ a ∧ u ≠ b)

theorem jump_iff_ordinary (p h q j) :
    G.Jump p h q j ↔ G.OrdinaryJump p h q j := by
  constructor
  · intro mv
    cases mv with
    | @a x z e ix iz px ne nz =>
      refine ⟨.inl x, .inr e, .inl z, ix, iz, px, ne, nz, ?_⟩
      intro u
      cases u <;> simp [occupied] <;> grind
    | @b x e f ix iy nf px he =>
      refine ⟨.inr f, .inl x, .inr e, ix, iy, nf, px, fun h => h he, ?_⟩
      intro u
      cases u <;> simp [occupied] <;> grind
  · rintro ⟨a,b,c,ab,bc,ha,hb,hc,update⟩
    cases a <;> cases b <;> cases c <;> simp [link,occupied] at ab bc ha hb hc
    · rename_i x e z
      have eq : q = fun u => (p u ∧ u ≠ x) ∨ u = z := by
        funext u
        simpa [occupied, or_comm] using propext (update (.inl u))
      have eh : j = fun g => h g ∨ g = e := by
        funext g
        have hu := update (.inr g)
        simp [occupied] at hu
        exact propext (by grind)
      rw [eq,eh]
      exact .a ab bc ha hb hc
    · rename_i f x e
      have eq : q = fun u => p u ∧ u ≠ x := by
        funext u
        simpa [occupied] using propext (update (.inl u))
      have eh : j = fun g => (h g ∧ g ≠ e) ∨ g = f := by
        funext g
        have hu := update (.inr g)
        simp [occupied] at hu
        exact propext (by grind)
      rw [eq,eh]
      exact .b ab bc ha hb hc



/-! ## Fixed starting hole refinements -/

/-- Reach a terminal position of size m - 1 from the stated position. -/
def Hits (p : V → Prop) (h : E → Prop) : Prop :=
  ∃ q j, G.Play p h q j ∧ G.Terminal q j ∧ G.pegs q j = G.es.length - 1

private theorem hits_of_play {p h f} (play : G.Play p h noneAt (one f)) :
    G.Hits p h := by
  refine ⟨noneAt,one f,play,G.terminal_of_independent (fun _ _ hx _ => False.elim hx),?_⟩
  rw [pegs,cnone,cone _ G.enodup f (G.emem f),Nat.zero_add]

def Second (z : V) : Prop :=
  ∃ x l, (x :: z :: l).Nodup ∧ (∀ u, u ∈ x :: z :: l) ∧ G.Walk (x :: z :: l)

def StartsAway (e : E) : Prop :=
  ∃ x y l, (x :: y :: l).Nodup ∧ (∀ u, u ∈ x :: y :: l) ∧ G.Walk (x :: y :: l)
    ∧ G.inc x e ∧ ¬ G.inc y e

/-- A fixed old hole must be the *second* vertex of an oriented
Hamiltonian path, and this condition suffices. -/
theorem old_hole_iff (conn : G.Connected) (deg : G.DegreeAtLeast 3) (z : V) :
    G.Hits (fun x => x ≠ z) noneAt ↔ G.Second z := by
  constructor
  · rintro ⟨q,j,play,term,hk⟩
    obtain ⟨emp,⟨f,hj⟩,_,_⟩ :=
      G.classify_play conn deg (.inl ⟨z,rfl,rfl⟩) play term (by omega)
    cases play with
    | done => exact False.elim ((congrFun hj f).mpr rfl)
    | step mv rest =>
      cases mv with
      | @a x w e hx hw px _ nw =>
        have wz : w = z := Classical.byContradiction nw
        subst w
        have eh : (fun g => noneAt g ∨ g = e) = one e := by funext g; simp [noneAt,one]
        have few : count G.es j ≤ 1 := by simp [hj, cone _ G.enodup f (G.emem f)]
        obtain ⟨g,l,_,nd,mem,th⟩ := G.extractAux rest emp few eh
        have mem' : ∀ u, u ∈ l ↔ u ≠ x := by
          intro u
          rw [mem]
          grind
        cases l with
        | nil =>
          have hz := (mem' z).mpr (Ne.symm px)
          exact False.elim (List.not_mem_nil hz)
        | cons y l =>
          have hy := G.thread_entry th
          have xy := Ne.symm ((mem' y).mp (List.mem_cons_self ..))
          have zy := G.ends_unique hx hw hy px xy
          subst y
          refine ⟨x,l,List.nodup_cons.mpr ⟨?_,nd⟩,?_,?_⟩
          · simp [mem']
          · intro u
            rw [List.mem_cons,mem']
            exact Classical.em _
          · rw [Walk]
            exact ⟨by rintro y l' h; cases h; exact ⟨px,e,hx,hw⟩,G.thread_walk nd th⟩
      | b _ _ _ _ impossible => exact False.elim impossible
  · rintro ⟨x,l,nd,all,walk⟩
    obtain ⟨xz,e,hx,hz⟩ := walk.1 z l rfl
    obtain ⟨nx,nd'⟩ := List.nodup_cons.mp nd
    have free : ∀ y t, l = y :: t → ¬G.inc y e := by
      rintro y t rfl hy
      have xy : x ≠ y := fun h => nx (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl h))))
      have zy : z ≠ y := fun h => (List.nodup_cons.mp nd').1 (List.mem_cons.mpr (.inl h))
      exact zy (G.ends_unique hx hz hy xz xy)
    obtain ⟨f,th⟩ := G.threadFrom (fun u => Nat.le_trans (by decide) (deg u)) nd' walk.2 hz free
    apply G.hits_of_play (f := f)
    refine .step (.a hx hz xz (fun h => h) (fun h => h rfl)) ?_
    have eh : (fun g => noneAt g ∨ g = e) = one e := by funext g; simp [noneAt,one]
    rw [eh]
    apply G.playAux nd' _ th
    intro u
    have hu := List.mem_cons.mp (all u)
    grind

/-- For a fixed subdivision hole y_e, start a Hamiltonian path at an
endpoint of e and take a *different* edge first. -/
theorem edge_hole_iff (conn : G.Connected) (deg : G.DegreeAtLeast 3) (e : E) :
    G.Hits allAt (one e) ↔ G.StartsAway e := by
  constructor
  · rintro ⟨q,j,play,term,hk⟩
    obtain ⟨emp,⟨f,hj⟩,_,_⟩ :=
      G.classify_play conn deg (.inr ⟨e,rfl,rfl⟩) play term (by omega)
    subst j q
    obtain ⟨l,nd,all,th⟩ := (G.edge_holes_iff e f).mp play
    cases l with
    | nil =>
      obtain ⟨x,_⟩ := conn.1
      exact False.elim (List.not_mem_nil (all x))
    | cons x l =>
      cases l with
      | nil =>
        obtain ⟨y,hy⟩ := G.nontrivial (fun u => Nat.le_trans (by decide) (deg u)) x
        exact False.elim (hy (List.mem_singleton.mp (all y)))
      | cons y l =>
        have walk := G.thread_walk nd th
        obtain ⟨g,he,hg,ne,tail⟩ := th
        refine ⟨x,y,l,nd,all,walk,he,?_⟩
        intro hye
        exact ne (G.simple (walk.1 y l rfl).1 hg (G.thread_entry tail) he hye)
  · rintro ⟨x,y,l,nd,all,walk,hx,hy⟩
    have free : ∀ u t, y :: l = u :: t → ¬G.inc u e := by
      rintro u t h
      cases h
      exact hy
    obtain ⟨f,th⟩ := G.threadFrom (fun u => Nat.le_trans (by decide) (deg u)) nd walk hx free
    exact G.hits_of_play ((G.edge_holes_iff e f).mpr ⟨_,nd,all,th⟩)

#print axioms jump_iff_ordinary
#print axioms independence_number
#print axioms theorem3
#print axioms corollary4
#print axioms old_hole_iff
#print axioms edge_hole_iff

end Graph
end
end Workshop17.Solitaire
