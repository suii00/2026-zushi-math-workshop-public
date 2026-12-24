import Cube
namespace Cube
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Bit zero is the leftmost letter. Set bits encode b. -/
def word3749 : Nat := 0x1fe9805e59fefc04d3fc2c8058107c18efee0f87fbe9c81c0434f740f2feaaff40f902e58067f7ea81c020160cfa8041e01687faa083f10680403c43f97f9c23fc053bc6fe60105887e3c03704fde03f1fdfc8d7f9c03e60cfd9602c77a0107100d07e469f7fa7e11fe5fef8080e3be03fdfeb2ff702f49dfee3df90717f8e7fa7480701be983bfc1077f8ff7d5033eff1aff3831d8c040e0f40dfea6fa380417880783bfb0103e1fefa2f1fef92f28383fba2cfd8081617d4c025e833f7f8ba60438ff3034020e041f1c1340201f389fbd380c077c080e07e827f7e8efed3c0201781aff7c12f80acff7fa7dc15f2e059f1fe8b4047ba01a010751df201c3fcd3e021a17b8dfe33e03dc0680637d904d00807ec3fc160806fe38046804037014ec2032f28041b8dfd5037d83dfc37053e21c020f23dfcc1d8100ec3fb08bfdfe72fb20e601779616fe5f80f1fde5feff03fa9820d3fdf81fef8ff283be5feff1e09d9017d540abfa4d009f040343b02018d02f982b97dfe4169f64160a7f8cfe3ea819fe47fbf01fbfc6b04038808df4fbfd07b8b1008fe82bef9008e402c03e58406808fb2bfc67c22df280dfee3f7f9782bf78fb2011c1ee01a09efc97e804b0402ac2df207e837f97ec407ca027c7f81bf94e

theorem witness_avoids : Avoids word3749 3749 := by
  apply certificate
  decide +kernel

/-- Number of true letters in a contiguous block of an ordinary finite word.
Positions beyond the word are padded by false; the theorem uses only in-bounds blocks. -/
def blockOnes {n : Nat} (word : Fin n → Bool) (s : Nat) : Nat → Nat
  | 0 => 0
  | p+1 =>
    let bit := if h : p+s < n then word ⟨p+s,h⟩ else false
    blockOnes word s p + if bit then 1 else 0

def unpack (w n : Nat) (i : Fin n) : Bool := w.testBit i.val

theorem unpack_counts (w n s p : Nat) (h : s+p ≤ n) :
    blockOnes (unpack w n) s p = ones w s p := by
  induction p with
  | zero => rfl
  | succ p ih =>
    have hb : p+s < n := by omega
    rw [blockOnes, ones, ih (by omega)]
    simp [hb, unpack]

theorem binary_word_of_length_3749 :
    ∃ word : Fin 3749 → Bool, ∀ s p : Nat, 3 ≤ p → s+3*p ≤ 3749 →
      ¬ (blockOnes word s p = blockOnes word (s+p) p ∧
         blockOnes word (s+p) p = blockOnes word (s+2*p) p) := by
  refine ⟨unpack word3749 3749, ?_⟩
  intro s p hp hn
  rw [unpack_counts _ _ _ _ (by omega), unpack_counts _ _ _ _ (by omega),
      unpack_counts _ _ _ _ (by omega)]
  exact witness_avoids s p hp hn

#print axioms binary_word_of_length_3749
end Cube
