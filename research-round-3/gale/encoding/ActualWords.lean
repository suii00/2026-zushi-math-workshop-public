import PrefixEncoding
import Inventory

namespace Gale.Encoding

def actualWords : List Word :=
  (GaleWitness.candidatePrefixes GaleWitness.maskWords).map prefixWord

/-- This counts actual input words of varying lengths, using the exact local
bit mask already checked by the kernel. No game-residual assertion is needed. -/
theorem actual_word_inventory : actualWords.Nodup ∧ actualWords.length = 1535997 := by
  refine ⟨candidate_words_nodup _ (Nat.le_of_eq GaleWitness.mask_shape), ?_⟩
  simpa only [actualWords, List.length_map] using GaleWitness.explicit_prefix_inventory.2

/-- Every actual prefix word can be completed by any admissible suffix of the
given width. The common suffix is the same word for unequal-width prefixes. -/
theorem actual_completion {low : Word} (member : low ∈ actualWords)
    {h : Nat} {high : Pos} (hf : Fits (h+1) high) (hs : Strict high)
    (ht : 2^h ≤ high.d) (budget : low.length+(h+1) ≤ 10) :
    let whole := low ++ encode (h+1) high
    NormalWord whole ∧ Strict (decode whole) ∧ InBox 1023 (decode whole) := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp member
  exact candidate_completion (Nat.le_of_eq GaleWitness.mask_shape) hp hf hs ht
    (by simpa only [prefixWord, encode_length] using budget)

/-- The remaining obligation is exactly the existence of an admissible common
suffix where the actual game answers differ for each distinct pair. -/
def GameWitnesses (words : List Word) : Prop :=
  ∀ p ∈ words, ∀ q ∈ words, p ≠ q →
    ∃ h high, Fits (h+1) high ∧ Strict high ∧ 2^h ≤ high.d ∧
      p.length+(h+1) ≤ 10 ∧ q.length+(h+1) ≤ 10 ∧
      ¬ (Losing (decode (p ++ encode (h+1) high)) ↔
         Losing (decode (q ++ encode (h+1) high)))

theorem state_bound_of_game_witnesses {M : DFA Column} [Fintype M.State]
    (hM : Correct M) (hw : GameWitnesses actualWords) : 1535997 ≤ Fintype.card M.State := by
  have inject : Function.Injective (fun i : Fin actualWords.length => M.run (actualWords.get i)) := by
    intro i j same
    by_contra distinct
    have diff : actualWords.get i ≠ actualWords.get j :=
      fun he => distinct (actual_word_inventory.1.injective_get he)
    have ip := List.get_mem actualWords i
    have jp := List.get_mem actualWords j
    obtain ⟨h, high, fits, strict, top, bi, bj, separates⟩ := hw _ ip _ jp diff
    have ni := (actual_completion ip fits strict top bi).1
    have nj := (actual_completion jp fits strict top bj).1
    exact separates ((hM _ ni).symm.trans
      ((M.accepts_append_of_run_eq same (encode (h+1) high)).trans (hM _ nj)))
  simpa only [Fintype.card_fin, actual_word_inventory.2] using Fintype.card_le_of_injective _ inject

#print axioms state_bound_of_game_witnesses

#print axioms actual_word_inventory
#print axioms actual_completion
end Gale.Encoding
