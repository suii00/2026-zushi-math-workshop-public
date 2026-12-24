import FixedWitness15
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp

namespace SixNew.Incidence
noncomputable section
def affine (p : Vec) : ℝ × ℝ := (p.x/(p.z:ℝ),p.y/(p.z:ℝ))
def evaluate (l : Vec) (p : ℝ × ℝ) : ℝ := l.x*p.1+l.y*p.2+l.z
def side (l : Vec) (p : ℝ × ℝ) : Int :=
  if 0 < evaluate l p then 1 else if evaluate l p < 0 then -1 else 0

theorem evaluate_mul (l p : Vec) (hz : 0 < p.z) :
    evaluate l (affine p) * (p.z : ℝ) = (dot l p : ℝ) := by
  have nz : (p.z : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hz)
  unfold evaluate affine dot
  push_cast
  field_simp

theorem side_affine (l p : Vec) (hz : 0 < p.z) :
    side l (affine p) = (dot l p).sign := by
  have pos : (0:ℝ) < p.z := by exact_mod_cast hz
  have e := evaluate_mul l p hz
  rcases lt_trichotomy (evaluate l (affine p)) 0 with neg|zero|plus
  · have h : (dot l p : ℝ) < 0 := e ▸ mul_neg_of_neg_of_pos neg pos
    have k : dot l p < 0 := by exact_mod_cast h
    simp [side, neg, not_lt_of_ge neg.le, Int.sign_eq_neg_one_of_neg k]
  · have h : (dot l p : ℝ) = 0 := by rw [←e, zero, zero_mul]
    have k : dot l p = 0 := by exact_mod_cast h
    simp [side, zero, k]
  · have h : 0 < (dot l p : ℝ) := e ▸ mul_pos plus pos
    have k : 0 < dot l p := by exact_mod_cast h
    simp [side, plus, Int.sign_eq_one_of_pos k]

private theorem affine_ne (p q : Vec) (hp : 0 < p.z) (hq : 0 < q.z)
    (h : unequalAffine p q = true) : affine p ≠ affine q := by
  intro eq
  have zp : (p.z : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hp)
  have zq : (q.z : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hq)
  have fx := congrArg Prod.fst eq
  have fy := congrArg Prod.snd eq
  change (p.x:ℝ)/p.z = (q.x:ℝ)/q.z at fx
  change (p.y:ℝ)/p.z = (q.y:ℝ)/q.z at fy
  have x : p.x*q.z=q.x*p.z := by exact_mod_cast (div_eq_div_iff zp zq).mp fx
  have y : p.y*q.z=q.y*p.z := by exact_mod_cast (div_eq_div_iff zp zq).mp fy
  simp [unequalAffine,x,y] at h

private theorem andParts {a b : Bool} (h : (a && b) = true) : a=true ∧ b=true := by
  simpa only [Bool.and_eq_true] using h

private theorem extra_bound (l : Vec) (ps : List (ℝ × ℝ)) :
    (ps.map (side l)).sum.natAbs ≤ ps.length := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have unit : (side l p).natAbs ≤ 1 := by unfold side; split_ifs <;> decide
    have h := Int.natAbs_add_le (side l p) (ps.map (side l)).sum
    simpa only [List.map_cons, List.sum_cons, List.length_cons] using
      (show _ ≤ ps.length+1 by omega : (side l p + (ps.map (side l)).sum).natAbs ≤ ps.length+1)

def determinedBalanced (r : Candidate) (extra : List (ℝ × ℝ)) : Prop :=
    (r.witness.x ≠ 0 ∨ r.witness.y ≠ 0) ∧
    (∃ p ∈ r.base.map affine, ∃ q ∈ r.base.map affine, p ≠ q ∧
      evaluate r.witness p = 0 ∧ evaluate r.witness q = 0) ∧
    (((r.base.map affine ++ extra).map (side r.witness)).sum).natAbs ≤ 2

/-- A recorded fixed pair determines the same line after any real free point is added. -/
theorem real_obstruction (r : Candidate) (ok : candidateOK r = true)
    (extra : List (ℝ × ℝ)) (size : extra.length = 6-r.fixedNew.length) :
    determinedBalanced r extra := by
  have cert := (andParts ok).2
  obtain ⟨hz, rest⟩ := andParts cert
  obtain ⟨normal, rest⟩ := andParts rest
  obtain ⟨pair, bound⟩ := andParts rest
  have positive (p) (h : p ∈ r.base) : 0<p.z :=
    decide_eq_true_eq.mp (List.all_eq_true.mp hz p h)
  have on (p) (h : p ∈ r.base) (e : dot r.witness p = 0) : evaluate r.witness (affine p) = 0 := by
    have pz : (p.z : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt (positive p h)
    have z := evaluate_mul r.witness p (positive p h)
    rw [e, Int.cast_zero] at z
    exact (mul_eq_zero.mp z).resolve_right pz
  refine ⟨by simpa using normal, ?_, ?_⟩
  · obtain ⟨p,hp,cond⟩ := List.any_eq_true.mp pair
    obtain ⟨lp,qs⟩ := andParts cond
    obtain ⟨q,hq,cond⟩ := List.any_eq_true.mp qs
    obtain ⟨lq,neq⟩ := andParts cond
    exact ⟨affine p,List.mem_map_of_mem hp,affine q,List.mem_map_of_mem hq,
           affine_ne p q (positive p hp) (positive q hq) neq,
           on p hp (beq_iff_eq.mp lp),on q hq (beq_iff_eq.mp lq)⟩
  · have ss : (r.base.map (fun p => side r.witness (affine p))).sum = score r.witness r.base := by
      unfold score
      congr 1
      exact List.map_congr_left fun p hp => side_affine _ _ (positive p hp)
    simp only [List.map_append, List.map_map, Function.comp_def, List.sum_append, ss]
    have t := Int.natAbs_add_le (score r.witness r.base) (extra.map (side r.witness)).sum
    have u := extra_bound r.witness extra
    have v := decide_eq_true_eq.mp bound
    omega

end
end SixNew.Incidence
