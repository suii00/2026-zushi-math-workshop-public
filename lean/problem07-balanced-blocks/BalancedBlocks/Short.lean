import BalancedBlocks.Alternating

namespace BalancedBlocks

/-- Extra minimizers with first bit b, in addition to the alternating word. -/
def exceptions (n : Nat) (b : Bool) : List (List Bool) :=
  match n with
  | 4 => [[b, b, !b, b], [b, !b, b, b]]
  | 5 => [[b, b, !b, b, !b], [b, !b, b, b, !b], [b, !b, b, !b, !b], [b, !b, !b, b, !b]]
  | _ => []

theorem exceptions_nil (n : Nat) (h4 : n ≠ 4) (h5 : n ≠ 5) (b : Bool) :
    exceptions n b = [] := by
  unfold exceptions
  split <;> simp_all

theorem exception_spec {n : Nat} {b : Bool} {w : List Bool} (hw : w ∈ exceptions n b) :
    InLanguage w ∧ w.length = n ∧ theta w = altMinimum n := by
  suffices h : (∃ x y z : Bool, w <:+: word [x, y, z]) ∧ w.length = n ∧ theta w = altMinimum n by
    obtain ⟨⟨x, y, z, hf⟩, hr⟩ := h
    exact ⟨⟨[x, y, z], hf⟩, hr⟩
  unfold exceptions at hw
  split at hw
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> cases b <;> decide +kernel
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> cases b <;> decide +kernel
  · simp at hw

def Classified (w : List Bool) : Prop :=
  altMinimum w.length ≤ theta w ∧
    (theta w = altMinimum w.length →
      ∃ b : Bool, w = alt b w.length ∨ w ∈ exceptions w.length b)

/-- Each endpoint is absent, 0, or 1. All 9 × (1+2+4+8) cuts are checked. -/
private theorem shortCases (x y : Option Bool) :
    Classified (x.toList ++ word [] ++ y.toList) ∧
    (∀ a, Classified (x.toList ++ word [a] ++ y.toList)) ∧
    (∀ a b, Classified (x.toList ++ word [a, b] ++ y.toList)) ∧
    (∀ a b c, Classified (x.toList ++ word [a, b, c] ++ y.toList)) := by
  unfold Classified
  cases x <;> cases y <;> decide +revert +kernel

private theorem oneEnd {w : List Bool} (hw : w.length ≤ 1) :
    ∃ x : Option Bool, w = x.toList := by
  cases w with
  | nil => exact ⟨none, rfl⟩
  | cons x t =>
    have ht : t = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hw; omega)
    subst t
    exact ⟨some x, rfl⟩

theorem shortClassification {l cs r : List Bool}
    (hl : l.length ≤ 1) (hr : r.length ≤ 1) (hcs : cs.length < 4) :
    Classified (l ++ word cs ++ r) := by
  obtain ⟨x, rfl⟩ := oneEnd hl
  obtain ⟨y, rfl⟩ := oneEnd hr
  obtain ⟨h0, h1, h2, h3⟩ := shortCases x y
  match cs with
  | [] => exact h0
  | [a] => exact h1 a
  | [a, b] => exact h2 a b
  | [a, b, c] => exact h3 a b c
  | _ :: _ :: _ :: _ :: _ => simp at hcs; omega

end BalancedBlocks
