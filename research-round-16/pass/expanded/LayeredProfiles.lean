import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace PassNim.Layered

/-- Distinct extensions beyond the first representative of each sampled parent
    are additional classes even when the sampled parents only cover part of the domain. -/
theorem extra_children {A B : Type*} [DecidableEq A] [DecidableEq B]
    (all sample : Finset A) (f : A → B) (h : sample ⊆ all) :
    (all.image f).card + sample.card ≤ all.card + (sample.image f).card := by
  have hs : sample.image f ⊆ all.image f := Finset.image_subset_image h
  have hd : all.image f \ sample.image f ⊆ (all \ sample).image f := by
    intro y hy
    obtain ⟨hyall, hys⟩ := Finset.mem_sdiff.mp hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hyall
    exact Finset.mem_image.mpr ⟨x, Finset.mem_sdiff.mpr
      ⟨hx, fun hm => hys (Finset.mem_image_of_mem f hm)⟩, rfl⟩
  have hc := (Finset.card_le_card hd).trans (Finset.card_image_le)
  have ha := Finset.card_le_card h
  have hb := Finset.card_le_card hs
  rw [Finset.card_sdiff_of_subset hs, Finset.card_sdiff_of_subset h] at hc
  omega

/-- Arithmetic for the certified 32,768-square specimens; the numerical input
    inequalities are supplied by the independent C++ replays. -/
theorem checked_counts (n₂ n₃ n₄ n₅ n₆ n₇ states : Nat)
    (b : 18362606 ≤ n₂) (a₃ : n₂ + 77577452 ≤ n₃ + 8959174)
    (a₄ : n₃ + 36931028 ≤ n₄ + 21428924)
    (a₅ : n₄ + 10691693 ≤ n₅ + 8684896)
    (a₆ : n₅ + 2545913 ≤ n₆ + 2320535)
    (a₇ : n₆ + 574515 ≤ n₇ + 549630) (final : n₇ ≤ states) : 104740048 ≤ states := by
  omega

#print axioms extra_children
#print axioms checked_counts
end PassNim.Layered
