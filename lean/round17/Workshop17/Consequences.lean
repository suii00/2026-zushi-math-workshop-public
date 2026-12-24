import Workshop17.ManyWins

namespace Workshop17.Nim
open Workshop17.Zeckendorf

/-- Realize exactly m distinct winning take sizes, including the total take. -/
theorem exactly_m (m : Nat) (p : 0 < m) :
    ∃ ds : List Nat, ds.Nodup ∧ ds.length = m ∧
      ∀ d, Win 2 6 6 (s m-8) d ↔ d ∈ ds := by
  let f := fun i => s (i+1)
  have inj : ∀ i j, f i = f j → i = j := by
    intro i j e
    unfold f at e
    rcases Nat.lt_trichotomy i j with h | h | h
    · have := s_growth (i := i+1) (j := j+1) (by omega); omega
    · exact h
    · have := s_growth (i := j+1) (j := i+1) (by omega); omega
  have nodup : ∀ l : List Nat, l.Nodup → (l.map f).Nodup := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.nodup_cons,List.map_cons,List.mem_map]
      rintro ⟨notin,h⟩
      refine ⟨?_,ih h⟩
      rintro ⟨b,hin,e⟩
      exact notin (inj _ _ e ▸ hin)
  refine ⟨(s m-8) :: (List.range (m-1)).map f,?_,by simp; omega,?_⟩
  · refine List.nodup_cons.mpr ⟨?_,nodup _ List.nodup_range⟩
    simp only [List.mem_map,List.mem_range]
    rintro ⟨i,lt,h⟩
    unfold f at h
    have := s_growth (i := i+1) (j := m) (by omega)
    omega
  · intro d
    rw [prescribed p, List.mem_cons,List.mem_map]
    apply or_congr_right
    simp only [List.mem_range,f]
    constructor
    · rintro ⟨i,ip,im,rfl⟩
      exact ⟨i-1,by omega,by rw [Nat.sub_add_cancel ip]⟩
    · rintro ⟨i,lt,rfl⟩
      exact ⟨i+1,by omega,by omega,rfl⟩

/-- A fully quantified version of the two opposite unbounded ratios.
For every requested factor, both inequalities hold for every sufficiently
large index, with the winning thresholds given explicitly. -/
theorem opposite (B : Nat) :
    ∃ J, ∀ j, J ≤ j →
      let z := if j%2 = 0 then 13 else 5
      Least 0 0 (F j-8) z ∧ Least 6 6 (F j-8) (F j-8) ∧
      Least 0 0 (F j) (F j) ∧ Least 6 6 (F j) 1 ∧
      B*z < F j-8 ∧ B*1 < F j := by
  have grow : ∀ i : Nat, i+1 ≤ F (i+2) := by
    intro i
    induction i with
    | zero => decide
    | succ i ih => exact Nat.lt_of_le_of_lt ih (fib_strict (by omega))
  refine ⟨13*B+14,?_⟩
  intro j hj
  have hi : 14 ≤ j := by omega
  have h := Nat.le_trans (grow (13*B+12)) (fib_mono (j := j) (by omega))
  have g := six_shifted_sole hi
  refine ⟨one_shift hi,⟨g.1,?_⟩,one_heap (First.single (by omega)),
    ⟨six_unit hi,fun _ w => w.1⟩,?_,by omega⟩
  · intro d w; have := g.2 d w; omega
  · split <;> omega

/-- For every smaller pair of equal heaps the two thresholds differ by
at most one, with no increase. -/
theorem smaller {a n : Nat} (ha : a < 6) (hn : 0 < n) :
    ∃ v z, Least a a n v ∧ Least 0 0 n z ∧ v ≤ z ∧ z ≤ v+1 := by
  obtain ⟨v,hv⟩ := equal_has_least a hn
  obtain ⟨z,hz⟩ := equal_has_least 0 hn
  exact ⟨v,z,hv,hz,small_least verified ha hv hz⟩

/-- The strict factor three is sharp even with the two nonempty side
heaps fixed at six. Both d and 3d+1 are winning at the same position. -/
theorem sharp_six (B : Nat) :
    ∃ d, B < d ∧ Win 2 6 6 (3*d+1) d ∧ Win 2 6 6 (3*d+1) (3*d+1) := by
  have odd : ∀ i, F (3*i+2) % 2 = 1 ∧ 2*i+1 ≤ F (3*i+2) := by
    intro i
    induction i with
    | zero => decide
    | succ i ih =>
      have a := fib_rec (3*i+2)
      have b := fib_rec (3*i+2+1)
      have c := fib_pos (j := 3*i+2+1) (by omega)
      rw [show 3*(i+1)+2 = 3*i+2+1+2 by omega]
      change F (3*i+2+1+2) = F (3*i+2+1) + F (3*i+2+2) at b
      omega
  let j := 3*(B+6)+2
  have h : F j % 2 = 1 ∧ 2*(B+6)+1 ≤ F j := odd _
  let d := (F j-9)/2
  have eq : F j-8 = 2*d+1 := by unfold d; omega
  have sole := six_shifted_sole (j := j) (by unfold j; omega)
  rw [eq] at sole
  refine ⟨d,by omega,?_,jump (equal_zero (by decide) _) (by omega)⟩
  have w := from_sole sole (d := d) (by omega) (by omega)
  rwa [show 2*d+1+d = 3*d+1 by omega] at w

end Workshop17.Nim
