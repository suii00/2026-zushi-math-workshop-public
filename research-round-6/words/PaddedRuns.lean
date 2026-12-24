import RepeatedRuns

namespace SevenRuns

private theorem deduplicated {α : Type} [BEq α] [LawfulBEq α] (xs : List α) :
    xs.eraseDups.Nodup := by
  match xs with
  | [] => simp
  | x::tail =>
    rw [List.eraseDups_cons,List.nodup_cons]
    refine ⟨by simp, deduplicated _⟩
termination_by xs.length
decreasing_by have h := List.length_filter_le (fun b => !(b == x)) tail; simp; omega

/-- Extending a word at its two ends preserves every literal square factor. -/
theorem square_factor_mono (pre w post : List Bool) :
    (squareFactors w).length ≤ (squareFactors (pre++(w++post))).length := by
  apply family_bound
  · unfold squareFactors
    exact deduplicated _
  · intro s hs
    obtain ⟨i,k,hi,hk,h⟩ := (mem_squareFactors _ _).mp hs
    apply (mem_squareFactors _ _).mpr
    refine ⟨pre.length+i,k,by simp; omega,by simp; omega,?_⟩
    dsimp only at h ⊢
    have eq : pre.length+i+(k+1) = pre.length+(i+(k+1)) := by omega
    rw [eq,List.drop_length_add_append,List.drop_length_add_append,
      List.drop_append_of_le_length (by omega : i ≤ w.length),
      List.drop_append_of_le_length (by omega : i+(k+1) ≤ w.length),
      List.take_append_of_le_length (by simp; omega),
      List.take_append_of_le_length (by simp; omega)]
    exact h

/-- A three-parameter extension: arbitrary padding on either or both ends when
the total added length is below b. Both a and b are unbounded. -/
theorem padded_seven (a b x y : Nat) (ha : 0<a) (hb : x+y<b) :
    let w := sevenWord (x+a) b a b a b (a+y)
    w.length/4+1 ≤ (squareFactors w).length := by
  let u := sevenWord a b a b a b a
  let pre := List.replicate x false
  let post := List.replicate y false
  have pad : pre ++ (u ++ post) = sevenWord (x+a) b a b a b (a+y) := by
    simp only [u,pre,post,sevenWord,expand,List.append_nil,Bool.not_false,Bool.not_true]
    rw [← List.replicate_append_replicate (n:=x) (m:=a),
        ← List.replicate_append_replicate (n:=a) (m:=y)]
    simp only [List.append_assoc]
  have hlo := square_factor_mono pre u post
  rw [pad] at hlo
  have hcore := equal_color_runs a b ha (by omega)
  change a+b ≤ (squareFactors u).length at hcore
  dsimp only
  have sz : (sevenWord (x+a) b a b a b (a+y)).length=4*a+3*b+x+y := by
    simp [sevenWord,expand];omega
  rw [sz]
  omega

#print axioms square_factor_mono
#print axioms padded_seven
end SevenRuns
