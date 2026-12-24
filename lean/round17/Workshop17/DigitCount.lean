/-
The number of positive integers below F k whose least occupied Fibonacci
digit has index j. The proof splits the interval at its largest digit.
-/
import Workshop17.Zeckendorf

namespace Workshop17.Zeckendorf

/-- Adjoining a nonadjacent high digit to the expansion of a smaller number. -/
theorem Z.append_high {i k n : Nat} (h : Z k n)
    (hn : n < F i) (hk : k ≤ i+1) : Z k (F (i+1) + n) := by
  induction h with
  | zero => rw [Nat.add_zero]; exact Z.single hk
  | @cons k j t ge tail ih =>
    have hji : j < i := by
      by_cases lt : j < i
      · exact lt
      have := fib_mono (i := i) (j := j) (by omega)
      omega
    rw [← Nat.add_assoc]
    exact .cons ge (ih (by omega) (by omega))

/-- The least occupied digit is unchanged for every strictly positive
offset in the upper interval. Offset zero is handled separately. -/
theorem index_add_high {i n : Nat} (hp : 0 < n) (hn : n < F i) :
    index (F (i+1) + n) = index n := by
  have f := first_of_pos hp
  have eq := f.eq
  have hji : index n < i := by
    by_cases lt : index n < i
    · exact lt
    have := fib_mono (i := i) (j := index n) (by omega)
    omega
  have a : First (F (i+1)+n) (index n) (F (i+1)+parent n) :=
    ⟨f.valid, f.tail.append_high (by omega) (by omega), by omega⟩
  exact a.index_eq

/-- The number of integers 0 ≤ m < N with m > 0 and least index j. -/
noncomputable def digitCount (j N : Nat) : Nat :=
  (List.range N).countP (fun m => decide (0 < m ∧ index m = j))

theorem digitCount_empty {j k : Nat} (h : k ≤ j) : digitCount j (F k) = 0 := by
  apply List.countP_eq_zero.mpr
  intro m hm good
  obtain ⟨hp,hi⟩ := of_decide_eq_true good
  have := List.mem_range.mp hm
  have eq := (first_of_pos hp).eq
  rw [hi] at eq
  have := fib_mono h
  omega

/-- The upper block repeats the digit counts in the length-F i block,
with one extra contribution from the offset zero precisely at j = i+1. -/
theorem digitCount_rec {i : Nat} (hi : 1 ≤ i) (j : Nat) :
    digitCount j (F (i+2)) =
      digitCount j (F (i+1)) + (digitCount j (F i) + if j = i+1 then 1 else 0) := by
  unfold digitCount
  rw [fib_rec,Nat.add_comm (F i),List.range_add,List.countP_append,List.countP_map]
  apply congrArg (Nat.add _)
  have hp := fib_pos hi
  obtain ⟨m,hm⟩ : ∃ m, F i = m+1 := ⟨F i-1,by omega⟩
  rw [hm,List.range_succ_eq_map,List.countP_cons,List.countP_cons]
  have tail :
      (List.map Nat.succ (List.range m)).countP
          ((fun n => decide (0 < n ∧ index n = j)) ∘ (fun n => F (i+1) + n)) =
        (List.map Nat.succ (List.range m)).countP
          (fun n => decide (0 < n ∧ index n = j)) := by
    apply List.countP_congr
    intro n h
    obtain ⟨x,xm,rfl⟩ := List.mem_map.mp h
    have := List.mem_range.mp xm
    have eq := index_add_high (i := i) (n := x.succ) (by omega) (by omega)
    simp only [Function.comp_apply,decide_eq_true_eq,eq]
    omega
  rw [tail]
  have pos := fib_pos (j := i+1) (by omega)
  have idx := (First.single (j := i+1) (by omega)).index_eq
  simp [pos,idx,eq_comm]


/-- Natural subtraction gives zero also when k ≤ j. -/
theorem digit_count (j k : Nat) (hj : 2 ≤ j) :
    digitCount j (F k) = F (k-j) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases low : k ≤ j
    · rw [digitCount_empty low, Nat.sub_eq_zero_of_le low]; rfl
    obtain ⟨i, rfl⟩ : ∃ i, k = i+2 := ⟨k-2,by omega⟩
    rw [digitCount_rec (by omega), ih (i+1) (by omega), ih i (by omega)]
    by_cases eq : j = i+1
    · rw [ite_eq_left eq, show i+1-j = 0 by omega, show i-j=0 by omega,
          show i+2-j=1 by omega]
      rfl
    · rw [ite_eq_right eq, Nat.add_zero,
          show i+2-j=i-j+2 by omega, show i+1-j=i-j+1 by omega, fib_rec (i-j)]
      omega

theorem least_digit_count {j k : Nat} (hj : 2 ≤ j) (_lt : j < k) :
    (List.range (F k)).countP (fun m => decide (0 < m ∧ index m = j)) = F (k-j) :=
  digit_count j k hj

#print axioms digit_count


theorem index_below {x k : Nat} (hp : 0 < x) (hx : x < F k) :
    index x < k := by
  by_cases lt : index x < k
  · exact lt
  have := fib_mono (i := k) (j := index x) (by omega)
  have := (first_of_pos hp).eq
  omega

/-- In summing over targets of unusually large winning moves there is
no right boundary loss at Fibonacci cutoffs. -/
theorem no_truncation {x k d : Nat} (hp : 0 < x) (hx : x < F k)
    (hd : 2*d < F (index x)) : x + d < F k := by
  have f := first_of_pos hp
  have := gap f.valid f.mem (Z.single (Nat.le_of_lt (index_below hp hx))) hx
  have hi := f.valid
  have h := fib_rec (index x - 2)
  rw [show index x-2+2=index x by omega, show index x-2+1=index x-1 by omega] at h
  have := fib_mono (i := index x-2) (j := index x-1) (by omega)
  omega

private noncomputable def belowWeight (w : Nat → Nat) (j n : Nat) : Nat :=
  if 0 < n ∧ index n < j then w (index n) else 0

private theorem weight_step (w : Nat → Nat) (j : Nat) (l : List Nat) :
    (l.map (belowWeight w (j+1))).sum =
    (l.map (belowWeight w j)).sum +
      l.countP (fun n => decide (0 < n ∧ index n = j)) * w j := by
  induction l with
  | nil => simp
  | cons n l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ih,
        List.countP_cons,Nat.add_mul]
    simp only [decide_eq_true_eq]
    by_cases eq : 0 < n ∧ index n = j
    · rw [ite_eq_left eq, Nat.one_mul]
      simp only [belowWeight,eq.2,eq.1, true_and, Nat.lt_succ_self, Nat.lt_irrefl,
                 ite_true, ite_false]
      omega
    · rw [ite_eq_right eq, Nat.zero_mul]
      have he : belowWeight w (j+1) n = belowWeight w j n := by
        unfold belowWeight
        split <;> split <;> omega
      rw [he]; omega

private theorem below_sum (w : Nat → Nat) (k j : Nat) :
    ((List.range (F k)).map (belowWeight w j)).sum =
      ((List.range j).map (fun i => if i < 2 then 0 else F (k-i) * w i)).sum := by
  induction j with
  | zero =>
    unfold belowWeight
    simp
    generalize List.range (F k) = l
    induction l with
    | nil => rfl
    | cons n l ih => simp [ih]
  | succ j ih =>
    rw [weight_step,ih,List.range_succ, List.map_append,List.sum_append]
    simp only [List.map_singleton,List.sum_cons,List.sum_nil,Nat.add_zero]
    apply congrArg (Nat.add _)
    by_cases low : j < 2
    · rw [ite_eq_left low]
      have hz : digitCount j (F k) = 0 := by
        apply List.countP_eq_zero.mpr
        intro n _ h
        obtain ⟨hp,he⟩ := of_decide_eq_true h
        have := (first_of_pos hp).valid
        omega
      exact (congrArg (· * w j) hz).trans (Nat.zero_mul _)
    · rw [ite_eq_right low]
      exact congrArg (· * w j) (digit_count j k (by omega))

/-- Counting with any natural weight, for example w j = (F j - 1) / 2. -/
theorem weighted_count (w : Nat → Nat) (k : Nat) :
    ((List.range (F k)).map (fun n => if 0 < n then w (index n) else 0)).sum =
      ((List.range k).map (fun i => if i < 2 then 0 else F (k-i) * w i)).sum := by
  rw [← below_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro n hn
  unfold belowWeight
  by_cases hp : 0 < n
  · simp [hp,index_below hp (List.mem_range.mp hn)]
  · simp [hp]

#print axioms no_truncation
#print axioms weighted_count
end Workshop17.Zeckendorf
