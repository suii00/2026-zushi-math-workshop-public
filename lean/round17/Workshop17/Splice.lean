/-
  Workshop problem 09, §6. A single alternating interval absorbs an
  arbitrary list of surplus left/right pairs. Only the local class
  relation is involved here, not the number-theoretic estimates.
-/
import Std

namespace Workshop17.Splice

variable {α : Type}

/-- A list of pairs encodes L x₁, R y₁, L x₂, R y₂, ...
The surrounding vertices are R prev and L next.
G takes the LEFT label first, even when traversing an R-L edge. -/
def Chain (G : α → α → Prop) (prev next : α) : List (α × α) → Prop
  | [] => G next prev
  | (x,y) :: ps => G x prev ∧ G x y ∧ Chain G y next ps

/-- z, m, o stand for the labels 0, -1, 1. No distinctness assumptions
or arithmetic on the labels are required for the construction. -/
def splice (z m o : α) (ps : List (α × α)) : List (α × α) :=
  ps.map (fun p => (z,p.2)) ++
  [(z,o)] ++
  List.replicate ps.length (m,o) ++
  [(m,z)] ++
  ps.map (fun p => (p.1,z))

theorem splice_length (z m o : α) (ps : List (α × α)) :
    (splice z m o ps).length = 3 * ps.length + 2 := by
  simp [splice]
  omega

/-- Exact ordered lists are stronger than equality of multiplicities. -/
theorem left_list (z m o : α) (ps : List (α × α)) :
    (splice z m o ps).map Prod.fst =
      List.replicate (ps.length+1) z ++
      List.replicate (ps.length+1) m ++ ps.map Prod.fst := by
  simp only [splice, List.map_append, List.map_replicate, List.map_map,
    Function.comp_def, List.map_const', List.replicate_succ', List.map_cons,
    List.map_nil, List.append_assoc]

theorem right_list (z m o : α) (ps : List (α × α)) :
    (splice z m o ps).map Prod.snd =
      ps.map Prod.snd ++ List.replicate (ps.length+1) o ++
      List.replicate (ps.length+1) z := by
  simp only [splice, List.map_append, List.map_replicate, List.map_map,
    Function.comp_def, List.map_const', List.replicate_succ, List.map_cons,
    List.append_assoc, List.cons_append, List.nil_append]

theorem connects {G : α → α → Prop} {z m o : α}
    (left : ∀ y, G z y) (right : ∀ x, G x z) (middle : G m o)
    (prev next : α) (ps : List (α × α)) :
    Chain G prev next (splice z m o ps) := by
  have tail : ∀ xs : List (α × α), Chain G z next (xs.map (fun p => (p.1,z))) := by
    intro xs
    induction xs with
    | nil => exact right next
    | cons p l ih => exact ⟨right p.1,right p.1,ih⟩
  have center : ∀ k, Chain G o next (List.replicate k (m,o) ++
        (m,z) :: ps.map (fun p => (p.1,z))) := by
    intro k
    induction k with
    | zero => exact ⟨middle,right m,tail ps⟩
    | succ k ih => exact ⟨middle,middle,ih⟩
  have start : ∀ (xs : List (α × α)) (r : α), Chain G r next
      (xs.map (fun p => (z,p.2)) ++ (z,o) :: (List.replicate ps.length (m,o) ++
        (m,z) :: ps.map (fun p => (p.1,z)))) := by
    intro xs
    induction xs with
    | nil => exact fun r => ⟨left r,left o,center _⟩
    | cons p l ih => exact fun r => ⟨left r,left p.2,ih p.2⟩
  simpa only [splice, List.append_assoc, List.cons_append, List.nil_append]
    using start ps prev

/-- The two projections equal the old multiset plus a copies of
(L0,R1) and b copies of (L(-1),R0), with arbitrary interleaving. -/
def Uses (z m o : α) (ps : List (α × α)) (a b : Nat) (out : List (α × α)) : Prop :=
  (out.map Prod.fst).Perm
    (ps.map Prod.fst ++ (List.replicate a z ++ List.replicate b m)) ∧
  (out.map Prod.snd).Perm
    (ps.map Prod.snd ++ (List.replicate a o ++ List.replicate b z))

theorem uses_splice (z m o : α) (ps : List (α × α)) :
    Uses z m o ps (ps.length+1) (ps.length+1) (splice z m o ps) := by
  unfold Uses
  rw [left_list, right_list, List.append_assoc (ps.map Prod.snd)]
  exact ⟨List.perm_append_comm,List.Perm.refl _⟩

theorem batch_splice {G : α → α → Prop} {z m o : α}
    (left : ∀ y, G z y) (right : ∀ x, G x z) (middle : G m o)
    (ps : List (α × α)) :
    (splice z m o ps).length = 3 * ps.length + 2 ∧
    Uses z m o ps (ps.length+1) (ps.length+1) (splice z m o ps) ∧
    ∀ prev next, Chain G prev next (splice z m o ps) :=
  ⟨splice_length z m o ps, uses_splice z m o ps,
    fun prev next => connects left right middle prev next ps⟩

#print axioms batch_splice


/-! ## Optimality under just these hypotheses and these two helper pairs

Use natural-number labels 0, 2, 1, 3 to stand for 0, -1, 1, and a
fourth label *. There is no implication about the additional compatible
pairs supplied by arithmetic in the original number-theoretic problem.
-/

def sparse (x y : Nat) : Prop := x = 0 ∨ y = 0 ∨ (x = 2 ∧ y = 1)

theorem sparse_hypotheses :
    (∀ y, sparse 0 y) ∧ (∀ x, sparse x 0) ∧ sparse 2 1 :=
  ⟨fun _ => .inl rfl,fun _ => .inr (.inl rfl),.inr (.inr ⟨rfl,rfl⟩)⟩

/-- Every preceding R* needs its own L0 successor, and each L* needs
a preceding R0. The right boundary is fixed at L*. -/
private theorem sparse_counts {r : Nat} {out : List (Nat × Nat)}
    (h : Chain sparse r 3 out) :
    (out.map Prod.snd).count 3 + (if r = 3 then 1 else 0) ≤ (out.map Prod.fst).count 0 ∧
    (out.map Prod.fst).count 3 + 1 ≤ (out.map Prod.snd).count 0 + (if r = 0 then 1 else 0) := by
  induction out generalizing r with
  | nil =>
    have hr : r = 0 := by simpa [Chain,sparse] using h
    simp [hr]
  | cons p out ih =>
    obtain ⟨x,y⟩ := p
    obtain ⟨hxr,_,ht⟩ := h
    obtain ⟨hl,hr⟩ := ih ht
    have h1 : (if r = 3 then 1 else 0) ≤ (if x = 0 then 1 else 0) := by
      unfold sparse at hxr
      grind
    have h2 : (if x = 3 then 1 else 0) ≤ (if r = 0 then 1 else 0) := by
      unfold sparse at hxr
      grind
    simp only [List.map_cons,List.count_cons,beq_iff_eq]
    omega

/-- Worst-case lower bound for the same helper pairs. It holds for
every output order, not only the specific order used by splice. -/
theorem worst_case (t a b : Nat) (out : List (Nat × Nat))
    (used : Uses 0 2 1 (List.replicate t (3,3)) a b out)
    (connected : Chain sparse 3 3 out) :
    t + 1 ≤ a ∧ t + 1 ≤ b ∧ 3 * t + 2 ≤ out.length := by
  have h := sparse_counts connected
  rw [used.1.count_eq 0, used.1.count_eq 3, used.2.count_eq 0, used.2.count_eq 3] at h
  have len := used.1.length_eq
  simp [List.count_replicate] at h len
  omega

#print axioms worst_case

end Workshop17.Splice
