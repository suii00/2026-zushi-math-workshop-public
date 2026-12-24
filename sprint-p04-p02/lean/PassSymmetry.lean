/-
PassSymmetry.lean: Row involution, injectivity/surjectivity, and mex upper bound `F a b ≤ a + b + 1`
for 3-heap Nim with a one-time Pass (`p = true`).
Zero sorry, zero native_decide, standard axioms only.
-/

import PassNimDef
import PassComplement

namespace PassNim

/-- Row Involution Theorem: `F a` is an involution on `Nat` (`F a (F a b) = b`). -/
theorem F_involution (a b : Nat) : F a (F a b) = b := by
  have h1 : Losing true a b (F a b) := (losing_true_iff_eq_F a b (F a b)).mpr rfl
  have h2 : Losing true a (F a b) b :=
    (losing_swap23 (2 * (a + b + F a b) + (true : Bool).toNat) true a b (F a b) rfl).mp h1
  exact ((losing_true_iff_eq_F a (F a b) b).mp h2).symm

/-- Right-injectivity of `F`: for every fixed `a`, `b ↦ F a b` is injective. -/
theorem F_inj_right (a : Nat) : Function.Injective (F a) := by
  intro b₁ b₂ h
  rw [← F_involution a b₁, h, F_involution a b₂]

/-- Left-injectivity of `F`: for every fixed `b`, `a ↦ F a b` is injective. -/
theorem F_inj_left (b : Nat) : Function.Injective (fun a => F a b) := by
  intro a₁ a₂ h
  dsimp only at h
  rw [F_symm a₁ b, F_symm a₂ b] at h
  exact F_inj_right b h

/-- Right-surjectivity of `F`: for every fixed `a`, `b ↦ F a b` is surjective. -/
theorem F_surj_right (a : Nat) : Function.Surjective (F a) :=
  fun c => ⟨F a c, F_involution a c⟩

/-- Every value `< F a b` or `= F a b` satisfies the constructive mex characterization. -/
theorem eq_F_of_conditions {a b c : Nat}
    (h1 : ∀ i < a, F i b ≠ c)
    (h2 : ∀ j < b, F a j ≠ c)
    (h3 : a + b + c ≠ 0 → c ≠ a ^^^ b)
    (h4 : ∀ k < c, (∃ i < a, F i b = k) ∨ (∃ j < b, F a j = k) ∨ (a + b > 0 ∧ a ^^^ b = k)) :
    F a b = c := by
  rcases Nat.lt_trichotomy c (F a b) with hlt | heq | hgt
  · rcases F_minimal hlt with ⟨i, hi, hik⟩ | ⟨j, hj, hjk⟩ | ⟨hpos, hxk⟩
    · exact absurd hik (h1 i hi)
    · exact absurd hjk (h2 j hj)
    · exact absurd hxk.symm (h3 (by omega))
  · exact heq.symm
  · rcases h4 (F a b) hgt with ⟨i, hi, hik⟩ | ⟨j, hj, hjk⟩ | ⟨hpos, hxk⟩
    · exact absurd hik (F_ne_left hi)
    · exact absurd hjk (F_ne_right hj)
    · exact absurd hxk.symm (F_ne_xor hpos)

private theorem length_filter_lt_of_mem_nat (p : Nat → Bool) (a : Nat) (l : List Nat)
    (ha : a ∈ l) (hp : p a = false) :
    (l.filter p).length < l.length := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.mem_cons] at ha
    simp only [List.filter_cons]
    rcases ha with rfl | hmem
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have hle : (xs.filter p).length ≤ xs.length := by
        clear ih hp
        induction xs with
        | nil => simp
        | cons y ys ihy =>
          simp only [List.filter_cons]
          cases p y <;> simp <;> omega
      omega
    · have hlt := ih hmem
      by_cases hpx : p x = true
      · simp only [hpx, ↓reduceIte, List.length_cons]; omega
      · simp only [hpx, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega

private theorem nat_pigeonhole_mem :
    ∀ (m : Nat) (l : List Nat), (∀ c < m, c ∈ l) → m ≤ l.length
  | 0, _, _ => Nat.zero_le _
  | m + 1, l, h => by
    have hm_mem : m ∈ l := h m (Nat.lt_succ_self m)
    let p : Nat → Bool := fun x => !(x == m)
    have hp_false : p m = false := by simp [p]
    have hlt_len : (l.filter p).length < l.length :=
      length_filter_lt_of_mem_nat p m l hm_mem hp_false
    have hm_sub : ∀ c < m, c ∈ l.filter p := by
      intro c hc
      rw [List.mem_filter]
      refine ⟨h c (Nat.lt_succ_of_lt hc), ?_⟩
      simp [p, Nat.ne_of_lt hc]
    have hle := nat_pigeonhole_mem m (l.filter p) hm_sub
    omega

/-- `mex l ≤ l.length` by finite pigeonhole on `{0, ..., l.length}`. -/
theorem mex_le_length (l : List Nat) : mex l ≤ l.length := by
  apply Classical.byContradiction
  intro hgt
  have hlt : l.length + 1 ≤ mex l := by omega
  have hmem : ∀ c < l.length + 1, c ∈ l := fun c hc => mem_of_lt_mex (Nat.lt_of_lt_of_le hc hlt)
  have hle := nat_pigeonhole_mem (l.length + 1) l hmem
  omega

private theorem length_collectLt :
    ∀ (n : Nat) (f : (i : Nat) → i < n → Nat), (collectLt n f).length = n
  | 0, _ => rfl
  | n + 1, f => by
    simp [collectLt, length_collectLt n]

/-- Constructive upper bound `F a b ≤ a + b + 1`. -/
theorem F_le_add_succ (a b : Nat) : F a b ≤ a + b + 1 := by
  by_cases hz : a + b = 0
  · have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb
    rw [F_zero_zero]
    omega
  · have hpos : a + b > 0 := by omega
    rw [F_eq_mex hpos]
    have hle := mex_le_length
      (collectLt a (fun i _ => F i b) ++ collectLt b (fun j _ => F a j) ++ [a ^^^ b])
    simp only [List.length_append, List.length_singleton, length_collectLt] at hle
    exact hle

/-- Constructive lower bound `b ≤ a + F a b + 1` (by `F_involution` + `F_le_add_succ`). -/
theorem F_sub_le (a b : Nat) : b ≤ a + F a b + 1 := by
  have h := F_le_add_succ a (F a b)
  rwa [F_involution] at h

/-- Global Lipschitz-style deviation bound: `|F a b - b| ≤ a + 1` for all `a, b : Nat`. -/
theorem abs_F_sub_le (a b : Nat) :
    (F a b : Int) - (b : Int) ≤ (a : Int) + 1 ∧
      -((a : Int) + 1) ≤ (F a b : Int) - (b : Int) := by
  have h1 := F_le_add_succ a b
  have h2 := F_sub_le a b
  omega

/-- Cyclic 3-fold symmetry of `F`: `F a b = c ↔ F c a = b`. -/
theorem F_eq_iff_cyclic (a b c : Nat) : F a b = c ↔ F c a = b := by
  constructor
  · intro h
    rw [F_symm, ← h, F_involution]
  · intro h
    rw [← h, F_symm c a, F_involution]

#print axioms F_involution
#print axioms F_inj_right
#print axioms F_inj_left
#print axioms F_surj_right
#print axioms eq_F_of_conditions
#print axioms mex_le_length
#print axioms F_le_add_succ
#print axioms F_sub_le
#print axioms abs_F_sub_le
#print axioms F_eq_iff_cyclic

end PassNim
