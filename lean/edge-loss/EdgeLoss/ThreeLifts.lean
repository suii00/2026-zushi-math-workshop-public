module

public import EdgeLoss.TreeWords

@[expose] public section

/-!
# Three successive sharp lifts

This is the equality case in PathPrice.md. When all three pair bounds
are tight, reverse requests in the first output are confined to its
first letter. The calculation uses the lift itself, not an estimate of
the number of possible words.
-/

namespace EdgeLoss.ThreeLifts

open TreeWords TreeWords.Letter

/-- A strict drop occurs when an R can fill an empty parent without
an adjustment. The final adjustment is accounted for separately. -/
def Clean : Bool → Word → Prop
  | _, [] => True
  | o, R :: w => o = true ∧ Clean true w
  | _, _ :: w => Clean false w

def End : Bool → Word → Prop
  | o, [] => o = false
  | _, R :: w => End true w
  | _, _ :: w => End false w

theorem clean_of_tight (o z : Bool) (w : Word) (he : z = true ∨ End o w)
    (ht : pairs (lift z o w) + o.toNat = w.length + z.toNat) :
    Clean o w := by
  induction w generalizing o with
  | nil => trivial
  | cons x w ih =>
    cases x <;> cases o <;> simp [Clean, lift, End, pairs] at he ht ⊢
    all_goals try exact ih _ he (by simp; omega)
    suffices pairs (lift z true w) + 1 ≤ w.length + z.toNat by omega
    clear ht ih
    induction w generalizing z with
    | nil => simp [End] at he; simp [lift,pairs,he]
    | cons x w ih =>
      cases x <;> simp [End,lift,pairs] at he ⊢
      all_goals first
        | have b := (lift_bounds z false w).2.2
          simp at b
          omega
        | have b := ih z he
          omega

theorem first_end (o b : Bool) (w : Word) (hc : Clean o w)
    (h : o = false ∨ ∃ x ∈ w, x ≠ R) : End b (lift true o w) := by
  induction w generalizing o b with
  | nil =>
    simp at h
    simp [h,lift,End]
  | cons x w ih =>
    cases x with
    | R =>
      simp [Clean] at hc
      obtain ⟨rfl,hc'⟩ := hc
      simp [End,lift]
      exact ih true false hc' (by simpa using h)
    | _ =>
      have a := fun t => ih false t (by simpa [Clean] using hc) (.inl rfl)
      cases o <;> simp [End,lift,a]

-- Three current occupancies and a flag saying the first lift has
-- emitted no letters yet. These six states suffice while all three
-- runs satisfy Clean.
private inductive Mode : Bool → Bool → Bool → Bool → Prop
  | start : Mode true true true true
  | f : Mode false false true false
  | s : Mode false true true true
  | e : Mode false true false false
  | r : Mode true false true false
  | ff : Mode false false false false

private def Forward (initial : Bool) (w : Word) : Prop :=
  outgoing (if initial then w.tail else w) = 0

private theorem scan (w : Word) {a b c i : Bool} (h : Mode a b c i)
    (h₁ : Clean a w)
    (h₂ : Clean b (lift true a w))
    (h₃ : Clean c (lift false b (lift true a w))) :
    Forward i (lift true a w) := by
  induction w generalizing a b c i with
  | nil => cases h <;> rfl
  | cons x w ih =>
    cases h <;> cases x <;> simp [lift, Clean, Forward, outgoing] at h₁ h₂ h₃ ⊢
    all_goals first
      | exact ih .f h₁ h₂ h₃
      | exact ih .s h₁ h₂ h₃
      | exact ih .e h₁ h₂ h₃
      | exact ih .r h₁ h₂ h₃
      | exact ih .ff h₁ h₂ h₃

theorem tail_forward (w : Word) (hw : ∃ x ∈ w, x ≠ R)
    (one : pairs (lift true true w) = w.length)
    (two : pairs (lift false true (lift true true w)) + 1 = (lift true true w).length)
    (three : pairs (lift true true (lift false true (lift true true w))) =
      (lift false true (lift true true w)).length) :
    outgoing (lift true true w).tail = 0 := by
  have hc := clean_of_tight true true w (.inl rfl) (by simp [one])
  exact scan w .start hc
    (clean_of_tight _ false _ (.inr (first_end _ _ _ hc (.inr hw))) (by simpa using two))
    (clean_of_tight _ true _ (.inl rfl) (by simp [three]))

private theorem forward_suffix (z : Bool) (w : Word) (h : outgoing w = 0) :
    outgoing (lift z false w) = 0 ∧ pairs (lift z false w) = w.length + z.toNat := by
  induction w with
  | nil => cases z <;> exact ⟨rfl,rfl⟩
  | cons x w ih =>
    cases x <;> simp [outgoing] at h
    all_goals
      obtain ⟨a,b⟩ := ih h
      simp [lift, pairs, outgoing, a, b]
      omega

private theorem forward_tail (w : Word) (h : outgoing w = 0) :
    outgoing w.tail = 0 := by
  cases w with
  | nil => rfl
  | cons x w => cases x <;> simp [outgoing] at h <;> exact h

/-- The reverse-letter restriction and equality in the pair bound
propagate along the rest of the path, until a word has only R. -/
theorem propagate (w : Word) (z : Bool) (h : outgoing w.tail = 0)
    (hn : ∃ x ∈ w, x ≠ R) :
    outgoing (lift z true w).tail = 0 ∧
      pairs (lift z true w) + 1 = w.length + z.toNat := by
  cases w with
  | nil => simp at hn
  | cons x w =>
    simp at h
    obtain ⟨a,b⟩ := forward_suffix z w h
    cases x with
    | R =>
      cases w with
      | nil => simp at hn
      | cons y w =>
        cases y <;> simp [outgoing] at h
        all_goals
          obtain ⟨c,d⟩ := forward_suffix z w h
          simp [lift, outgoing, pairs, c, d]
          omega
    | _ =>
      simp [lift, pairs, a, b, forward_tail _ a]
      omega

end EdgeLoss.ThreeLifts
