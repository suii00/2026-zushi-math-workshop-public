import Std

namespace Shuffle

/-- A successful run from the indicated queue, reading all remaining letters. -/
inductive Drains {α : Type} (k : Nat) : List α → List α → Prop
  | done : Drains k [] []
  | push {q w} (a : α) (room : q.length < k)
      (rest : Drains k (q ++ [a]) w) : Drains k q (a :: w)
  | pop {q w} (a : α) (fits : (a :: q).length ≤ k)
      (rest : Drains k q w) : Drains k (a :: q) (a :: w)

/-- The original letters appear in order, each before its capacity deadline.
The two counters count original letters popped and input positions read. -/
inductive InTime {α : Type} (k n : Nat) : Nat → Nat → List α → List α → Prop
  | nil {i t w} : InTime k n i t [] w
  | skip {i t q w} (a : α) (rest : InTime k n i (t+1) q w) :
      InTime k n i t q (a :: w)
  | matchHead {i t q w} (a : α) (deadline : t+n ≤ k+2*i)
      (rest : InTime k n (i+1) (t+1) q w) : InTime k n i t (a :: q) (a :: w)

private theorem tracked {α : Type} {k : Nat} {q w : List α} (run : Drains k q w) :
    ∀ (old later : List α) (i t n : Nat),
      q = old ++ later → t+n=q.length+2*i → InTime k n i t old w := by
  induction run with
  | done =>
    intro old later i t n eq _
    cases old with
    | nil => exact .nil
    | cons => simp at eq
  | @push q w a room rest ih =>
    intro old later i t n eq balance
    apply InTime.skip
    apply ih old (later ++ [a]) i (t+1) n
    · simp [eq, List.append_assoc]
    · simp; omega
  | @pop q w a fits rest ih =>
    intro old later i t n eq balance
    cases old with
    | nil => exact .nil
    | cons b bs =>
      simp only [List.cons_append, List.cons.injEq] at eq
      obtain ⟨rfl, tail⟩ := eq
      apply InTime.matchHead
      · omega
      · apply ih bs later (i+1) (t+1) n tail
        simp at balance
        omega

theorem lookahead_necessary {α : Type} {k : Nat} {q w : List α}
    (run : Drains k q w) : InTime k q.length 0 0 q w :=
  tracked run q [] 0 0 q.length (by simp) (by simp)

/-- A viable partial run is one with a successful suffix. Closure only needs
to cover such states. This allows the verifier to discard infeasible queues. -/
inductive Path {S : Type} (step : S → S → Prop) : S → S → Prop
  | nil (x) : Path step x x
  | cons {x y z} : step x y → Path step y z → Path step x z

theorem no_completion {S : Type} (step : S → S → Prop) (bad inv : S → Prop)
    (safe : ∀ x, inv x → ¬ bad x)
    (closed : ∀ x y z, inv x → step x y → Path step y z → bad z → inv y)
    {x z} (p : Path step x z) (hx : inv x) : ¬ bad z := by
  intro hb
  induction p with
  | nil x => exact safe x hx hb
  | cons h tail ih => exact ih (closed _ _ _ hx h tail hb) hb

#print axioms lookahead_necessary
#print axioms no_completion
end Shuffle
