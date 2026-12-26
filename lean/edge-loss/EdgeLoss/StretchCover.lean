module
public import EdgeLoss.EarSweep

@[expose] public section

/-! The two exhaustive splits used in the subdivision checks.
Indices label the paths after marking the root. There is no bound on
the target vector z. Legality of each proposed play is a separate input. -/

namespace EdgeLoss.StretchCover

variable {m : ℕ}

structure Region (m : ℕ) where
  lo : Fin m → ℕ
  free : Fin m → Prop

variable (B : Region m) (z : Fin m → ℕ)

def Fits : Prop :=
  ∀ i, B.lo i ≤ z i ∧ B.lo i % 2 = z i % 2 ∧ (z i ≠ B.lo i → B.free i)

def grow (i : Fin m) (freeze : Fin m → Prop) : Region m where
  lo j := B.lo j + if j = i then 2 else 0
  free j := B.free j ∧ ¬ freeze j

theorem grow_iff (i : Fin m) (f : Fin m → Prop) (ok : ¬ f i) :
    B.free i ∧ Fits (grow B i f) z ↔
    Fits B z ∧ B.lo i < z i ∧ ∀ j, f j → z j = B.lo j := by
  constructor
  · rintro ⟨hi, hz⟩
    refine ⟨?_, ?_, ?_⟩
    · intro j
      have h := hz j
      by_cases e : j = i
      · subst j
        simp only [grow, ite_true] at h
        exact ⟨by omega, by omega, fun _ => hi⟩
      · simp only [grow, ite_eq_right e, Nat.add_zero] at h
        exact ⟨h.1,h.2.1,fun a => (h.2.2 a).1⟩
    · have h := hz i
      simp only [grow, ite_true] at h
      omega
    · intro j hj
      have e : j ≠ i := by rintro rfl; exact ok hj
      have h := hz j
      simp only [grow, ite_eq_right e, Nat.add_zero] at h
      by_contra bad
      exact (h.2.2 bad).2 hj
  · rintro ⟨h, lt, old⟩
    have hi := (h i).2.2 (by omega)
    refine ⟨hi, ?_⟩
    intro j
    have hj := h j
    by_cases e : j = i
    · subst j
      simp only [grow, ite_true]
      exact ⟨by omega, by omega, fun _ => ⟨hi, ok⟩⟩
    · simp only [grow, ite_eq_right e, Nat.add_zero]
      exact ⟨hj.1,hj.2.1,fun ne => ⟨hj.2.2 ne, fun a => ne (old j a)⟩⟩

theorem parallel (i j : Fin m) (ne : i ≠ j) (hi : B.lo i = 0) (hj : B.lo j = 0) :
    Fits B z ∧ (z i ≠ 0 ∨ z j ≠ 0) ↔
    (B.free i ∧ Fits (grow B i (fun _ => False)) z) ∨
    (B.free j ∧ Fits (grow B j (fun k => k = i)) z) := by
  rw [grow_iff B z i _ (by simp), grow_iff B z j _ ne.symm]
  simp only [hi,hj,forall_eq,IsEmpty.forall_iff,implies_true,and_true]
  constructor
  · rintro ⟨hz, h⟩
    by_cases a : z i = 0
    · exact Or.inr ⟨hz,by omega,a⟩
    · exact Or.inl ⟨hz,by omega⟩
  · rintro (⟨hz,h⟩ | ⟨hz,h,_⟩)
    · exact ⟨hz,Or.inl (by omega)⟩
    · exact ⟨hz,Or.inr (by omega)⟩

def earlier (S : Finset (Fin m)) (i j : Fin m) := j < i ∧ j ∉ S

theorem partition (S : Finset (Fin m)) :
    Fits B z ↔
    (Fits B z ∧ ∀ j, j ∉ S → z j = B.lo j) ∨
    ∃ i, i ∉ S ∧ B.free i ∧ Fits (grow B i (earlier S i)) z := by
  classical
  constructor
  · intro hz
    by_cases h : ∀ j, j ∉ S → z j = B.lo j
    · exact Or.inl ⟨hz,h⟩
    push Not at h
    obtain ⟨k,hk,ne⟩ := h
    let bad := Finset.univ.filter fun j => j ∉ S ∧ z j ≠ B.lo j
    have hbad : bad.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk,ne⟩⟩
    let i := bad.min' hbad
    have hi : i ∈ bad := Finset.min'_mem bad hbad
    obtain ⟨out,changed⟩ := (Finset.mem_filter.mp hi).2
    refine Or.inr ⟨i,out,?_⟩
    rw [grow_iff B z i _ (by simp [earlier])]
    refine ⟨hz, lt_of_le_of_ne (hz i).1 (Ne.symm changed), ?_⟩
    rintro j ⟨less,unprotected⟩
    by_contra notfixed
    have hj : j ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _,unprotected,notfixed⟩
    exact (not_lt_of_ge (Finset.min'_le bad j hj)) less
  · rintro (⟨hz,_⟩ | ⟨i,_,next⟩)
    · exact hz
    · exact ((grow_iff B z i _ (by simp [earlier])).mp next).1

theorem unique_child (S : Finset (Fin m)) {i j : Fin m}
    (hi : i ∉ S) (hj : j ∉ S)
    (ci : B.free i ∧ Fits (grow B i (earlier S i)) z)
    (cj : B.free j ∧ Fits (grow B j (earlier S j)) z) : i = j := by
  obtain ⟨_,li,fi⟩ := (grow_iff B z i _ (by simp [earlier])).mp ci
  obtain ⟨_,lj,fj⟩ := (grow_iff B z j _ (by simp [earlier])).mp cj
  rcases lt_trichotomy i j with less|same|more
  · exact (li.ne (fj i ⟨less,hi⟩).symm).elim
  · exact same
  · exact (lj.ne (fi j ⟨more,hj⟩).symm).elim

/-- A finite branching proof. Validity rules out non-simple subdivisions.
The record at a play node has to justify its whole family of extensions. -/
inductive Cover (valid goal : (Fin m → ℕ) → Prop) : Region m → Prop where
  | bare (B : Region m) (i j : Fin m) (ne : i ≠ j)
      (hi : B.lo i = 0) (hj : B.lo j = 0)
      (good : ∀ w, valid w → w i ≠ 0 ∨ w j ≠ 0)
      (first : B.free i → Cover valid goal (grow B i (fun _ => False)))
      (second : B.free j → Cover valid goal (grow B j (fun k => k = i))) :
      Cover valid goal B
  | play (B : Region m) (S : Finset (Fin m))
      (record : ∀ w, valid w → Fits B w → (∀ j, j ∉ S → w j = B.lo j) → goal w)
      (next : ∀ i, i ∉ S → B.free i → Cover valid goal (grow B i (earlier S i))) :
      Cover valid goal B

theorem sound {valid goal : (Fin m → ℕ) → Prop}
    (tree : Cover valid goal B) (ok : valid z) (fits : Fits B z) : goal z := by
  induction tree with
  | bare R i j ne hi hj good _ _ ih₁ ih₂ =>
    rcases (parallel R z i j ne hi hj).mp ⟨fits,good z ok⟩ with ⟨free,h⟩|⟨free,h⟩
    · exact ih₁ free h
    · exact ih₂ free h
  | play R S record _ ih =>
    rcases (partition R z S).mp fits with ⟨h,fixed⟩|⟨i,away,free,h⟩
    · exact record z ok h fixed
    · exact ih i away free h

/-- Transfer the order and absolute excess bounds to a common extension. -/
theorem transfer {H a n k : ℕ} (cost : 5*(H+a)+1 ≤ 6*n) (size : n ≤ 53) :
    5*((H+k)+(a+k))+1 ≤ 6*(n+2*k) ∧ (H+k)+(a+k) ≤ n+2*k+10 := by
  omega

/-- The two ceilings for the root and its continuation must be paired
with the independence bound for the entire attached path. -/
theorem arm_cost (r s : ℕ) :
    (r+1)/2 + 2 + (s+1)/2 + (r+s+1)/2 ≤ r+s+3 := by
  omega

end EdgeLoss.StretchCover
