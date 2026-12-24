import Std

namespace SevenRuns

/-- Expand positive run lengths to a literal binary word. -/
def expand : Bool → List Nat → List Bool
  | _, [] => []
  | p, r::rs => List.replicate r p ++ expand (!p) rs

def positive (rs : List Nat) := ∀ n ∈ rs, 0 < n

def headCount (p : Bool) : List Bool → Nat
  | [] => 0
  | q::rest => if p=q then headCount p rest + 1 else 0

private theorem recoverFirst (p : Bool) (n : Nat) (rs : List Nat) (h : positive rs) :
    headCount p (List.replicate n p ++ expand (!p) rs) = n := by
  induction n with
  | zero =>
    cases rs with
    | nil => rfl
    | cons r rs =>
      have hr := h r (by simp)
      cases r with
      | zero => omega
      | succ r => cases p <;> simp [expand, List.replicate_succ,headCount]
  | succ n ih =>
    simp [List.replicate_succ,headCount,ih]

theorem first_symbol (p : Bool) (r : Nat) (rs : List Nat) (h : 0<r) :
    (expand p (r::rs)).head? = some p := by
  cases r with
  | zero => omega
  | succ r => simp [expand,List.replicate_succ]

/-- Within a starting color the positive run-length descriptor is unique. -/
theorem descriptor_injective (p : Bool) (xs ys : List Nat) (hx : positive xs)
    (hy : positive ys) (eq : expand p xs = expand p ys) : xs=ys := by
  induction xs generalizing p ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      have h := first_symbol p y ys (hy y (by simp))
      rw [← eq] at h
      contradiction
  | cons x xs ih =>
    have hxs : positive xs := fun n hn => hx n (List.mem_cons_of_mem _ hn)
    cases ys with
    | nil =>
      have h := first_symbol p x xs (hx x (by simp))
      rw [eq] at h
      contradiction
    | cons y ys =>
      have hys : positive ys := fun n hn => hy n (List.mem_cons_of_mem _ hn)
      have h := congrArg (headCount p) eq
      change headCount p (List.replicate x p ++ expand (!p) xs) =
        headCount p (List.replicate y p ++ expand (!p) ys) at h
      rw [recoverFirst p x xs hxs, recoverFirst p y ys hys] at h
      subst y
      have tail := (List.append_right_inj (List.replicate x p)).mp eq
      exact congrArg (x::·) (ih (!p) ys hxs hys tail)

/-- Any two valid endpoint lengths select a genuine contiguous factor. -/
theorem endpoint_factor (p q : Bool) (A E u v : Nat) (middle : List Bool)
    (hu : u ≤ A) (hv : v ≤ E) :
    ∃ pre post : List Bool, List.replicate A p ++ middle ++ List.replicate E q =
      pre ++ (List.replicate u p ++ middle ++ List.replicate v q) ++ post := by
  refine ⟨List.replicate (A-u) p, List.replicate (E-v) q, ?_⟩
  have ha : A-u+u=A := by omega
  have he : v+(E-v)=E := by omega
  calc
    _ = (List.replicate (A-u) p ++ List.replicate u p) ++ middle ++
        (List.replicate v q ++ List.replicate (E-v) q) := by
      rw [List.replicate_append_replicate, List.replicate_append_replicate, ha, he]
    _ = _ := by simp only [List.append_assoc]

#print axioms first_symbol
#print axioms descriptor_injective
#print axioms endpoint_factor
end SevenRuns
