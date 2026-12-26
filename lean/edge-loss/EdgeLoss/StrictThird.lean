module
public import EdgeLoss.Game

@[expose] public section

/-! A pendant starting hole or one starting hole in each component.
The fixed-hole one-third estimate and the upper bound using the
cover size are inputs. See StrictThird.md. -/

namespace EdgeLoss.StrictThird

open SimpleGraph Finset

open scoped Classical

variable {V : Type} {G : SimpleGraph V} {x e : V}
    {A p q r : Finset V}

/-- A segment of a four-operation play. Only a fill at x is free.
The finite board A is a subset of the ambient graph's vertices. -/
inductive Play (G : SimpleGraph V) (A : Finset V) (x : V) :
    Finset V → Finset V → ℕ → Prop
  | nil (p : Finset V) : Play G A x p p 0
  | jump {p q : Finset V} (h : Jump G p q) (dest : q ⊆ A) : Play G A x p q 1
  | fill {p : Finset V} (h : x ∉ p) (hx : x ∈ A) : Play G A x p (insert x p) 0
  | clear {p : Finset V} (h : x ∈ p) : Play G A x p (p.erase x) 1
  | pair {p : Finset V} {y : V} (a : G.Adj x y) (h : x ∈ p) (hy : y ∈ p) :
      Play G A x p ((p.erase x).erase y) 1
  | slide {p : Finset V} {y : V} (a : G.Adj x y) (h : x ∈ p) (hy : y ∉ p) (dest : y ∈ A) :
      Play G A x p (insert y (p.erase x)) 1
  | append {p q r : Finset V} {i j : ℕ} (a : Play G A x p q i) (b : Play G A x q r j) :
      Play G A x p r (i+j)

def Stable (G : SimpleGraph V) (p : Finset V) := ∀ a ∈ p, ∀ b ∈ p, ¬ G.Adj a b

def Minimal (G : SimpleGraph V) (A : Finset V) (x : V) (m : ℕ) :=
  ∀ q k, Play G A x A q k → Stable G q → m ≤ k

private theorem jump_size (h : Jump G p q) : p.card = q.card + 1 := by
  obtain ⟨a,b,c,ab,_,ha,hb,hc,rfl⟩ := h
  have h1 := card_erase_add_one ha
  have h2 := card_erase_add_one (show b ∈ p.erase a by simp [ab.ne',hb])
  rw [card_insert_of_notMem (by simp [hc])]
  omega

private theorem smaller (h : Relation.ReflTransGen (Jump G) p q) : q.card ≤ p.card := by
  induction h with
  | refl => exact le_rfl
  | tail _ j ih => have := jump_size j; omega

section Pendant

variable [Fintype V]

/-- The leaf cannot be the middle of a jump. When it is an endpoint
the projected action is either a slide or a pair removal. -/
theorem project_jump (leaf : ∀ a, G.Adj e a → a = x) (h : Jump G p q) :
    Play G (univ.erase e) x (p.erase e) (q.erase e) 1 := by
  obtain ⟨a,b,c,ab,bc,ha,hb,hc,rfl⟩ := h
  have ac : a ≠ c := fun w => hc (w ▸ ha)
  have be : b ≠ e := by
    rintro rfl
    exact ac ((leaf _ ab.symm).trans (leaf _ bc).symm)
  by_cases ae : a = e
  · subst a
    have bx := leaf _ ab
    subst b
    have eq : (insert c ((p.erase e).erase x)).erase e = insert c ((p.erase e).erase x) := by
      apply erase_eq_of_notMem
      simp [ac]
    rw [eq]
    exact .slide bc (by simp [be,hb]) (by simp [hc]) (by simp [Ne.symm ac])
  by_cases ce : c = e
  · subst c
    have bx := leaf _ bc.symm
    subst b
    have eq : (insert e ((p.erase a).erase x)).erase e = ((p.erase e).erase x).erase a := by
      ext v
      simp only [mem_erase,mem_insert]
      grind
    rw [eq]
    exact .pair ab.symm (by simp [be,hb]) (by simp [ae,ha])
  apply Play.jump _ (erase_subset_erase _ (subset_univ _))
  exact ⟨a,b,c,ab,bc,by simp [ae,ha],by simp [be,hb],by simp [hc],by
    ext v
    simp only [mem_erase,mem_insert]
    grind⟩

theorem project (leaf : ∀ a, G.Adj e a → a = x)
    (h : Relation.ReflTransGen (Jump G) p q) :
    Play G (univ.erase e) x (p.erase e) (q.erase e) (p.card - q.card) := by
  induction h with
  | refl => simpa using (Play.nil (G := G) (A := univ.erase e) (x := x) (p.erase e))
  | @tail a b h step ih =>
    have le := smaller h
    have := jump_size step
    rw [show p.card - b.card = (p.card - a.card)+1 by omega]
    exact ih.append (project_jump leaf step)

theorem optional {m α : ℕ} (leaf : ∀ a, G.Adj e a → a = x)
    (minimal : Minimal G (univ.erase e) x m)
    (path : Relation.ReflTransGen (Jump G) (univ.erase e) q)
    (endgame : Stable G q) (third : α+1 ≤ 3*q.card) :
    3*(m+α)+1 ≤ 3*(univ.erase e).card + 2*α := by
  have h := project leaf path
  rw [erase_idem] at h
  have bound := minimal _ _ h (fun a ha b hb =>
    endgame a (mem_of_mem_erase ha) b (mem_of_mem_erase hb))
  have le := smaller path
  omega

end Pendant


section Components

variable {S R : Finset V} {y : V}

def Inside (G : SimpleGraph V) (S p q : Finset V) := Jump G p q ∧ q ⊆ S

private theorem lift_step (dis : Disjoint S R) (sub : S ∪ R ⊆ A)
    (hp : p ⊆ S) (h : Inside G S p q) : Play G A x (p ∪ R) (q ∪ R) 1 := by
  obtain ⟨⟨a,b,c,ab,bc,ha,hb,hc,rfl⟩,hq⟩ := h
  have step := (show insert c ((p.erase a).erase b) ∪ R ⊆ A from
    Subset.trans (union_subset_union hq (Subset.refl R)) sub)
  have cs := hq (mem_insert_self c _)
  have cr := disjoint_left.mp dis cs
  apply Play.jump _ step
  have ar := disjoint_left.mp dis (hp ha)
  have br := disjoint_left.mp dis (hp hb)
  exact ⟨a,b,c,ab,bc,mem_union_left _ ha,mem_union_left _ hb,by simp [hc,cr],by
    ext v
    simp only [mem_erase,mem_insert,mem_union]
    grind⟩

private theorem lift_path (dis : Disjoint S R) (sub : S ∪ R ⊆ A)
    (hp : p ⊆ S) (path : Relation.ReflTransGen (Inside G S) p q) :
    Play G A x (p ∪ R) (q ∪ R) (p.card-q.card) ∧ q ⊆ S ∧ q.card ≤ p.card := by
  induction path with
  | refl =>
    refine ⟨?_,hp,le_rfl⟩
    rw [Nat.sub_self]
    exact .nil _
  | @tail a b _ step ih =>
    obtain ⟨play,sa,le⟩ := ih
    have := jump_size step.1
    rw [show p.card-b.card = (p.card-a.card)+1 by omega]
    exact ⟨play.append (lift_step dis sub sa step),step.2,by omega⟩

/-- Remove the root and the first peg of a component. The other components
may be in arbitrary states and are left unchanged. -/
theorem component (dis : Disjoint S R) (sub : S ∪ R ⊆ A)
    (outside : x ∉ S ∪ R) (adj : G.Adj x y) (hy : y ∈ S)
    (path : Relation.ReflTransGen (Inside G S) (S.erase y) q) :
    Play G A x (insert x (S ∪ R)) (q ∪ R) (S.card-q.card) := by
  obtain ⟨play,_,le⟩ := lift_path (x := x) dis sub (erase_subset _ _) path
  have yr := disjoint_left.mp dis hy
  have pair := Play.pair (A := A) adj (mem_insert_self x (S ∪ R))
    (mem_insert_of_mem (mem_union_left _ hy))
  rw [erase_insert outside,show (S ∪ R).erase y = S.erase y ∪ R by
    ext v
    simp only [mem_union,mem_erase]
    grind] at pair
  have := card_erase_add_one hy
  rw [show S.card-q.card = 1+((S.erase y).card-q.card) by omega]
  exact pair.append play

end Components

/-- The one-vertex case is the empty sum. -/
theorem mandatory {ι : Type} [Fintype ι] {m n α : ℕ} (s a f : ι → ℕ)
    (size : n = 1+∑ i, s i) (ind : α = 1+∑ i, a i)
    (third : ∀ i, a i ≤ 3*f i) (fits : ∀ i, f i ≤ s i)
    (cost : m ≤ ∑ i, (s i-f i)) :
    3*(m+α)+2 ≤ 3*n+2*α := by
  have h := sum_le_sum (s := univ) (fun i _ => third i)
  rw [← mul_sum] at h
  have k : (∑ i, (s i-f i)) + (∑ i, f i) = ∑ i, s i := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun i _ => Nat.sub_add_cancel (fits i))
  omega

theorem ratio {m n α t : ℕ} (third : 3*(m+α)+1+t ≤ 3*n+2*α)
    (cover : 3*(m+α)+2*α ≤ 5*n) :
    3*(m+α)+1 ≤ 4*n ∧
    (3*(m+α)+1 = 4*n → α = (n+1)/2 ∧ (n%6 = 1 ∨ (n%6 = 4 ∧ t = 0))) := by
  omega

end EdgeLoss.StrictThird
