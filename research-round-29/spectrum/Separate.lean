import EdgeLoss.PriceTransfer

namespace Separate29

open EdgeLoss EdgeLoss.StrictThird SimpleGraph Finset
open scoped Classical

variable {V I : Type} {G : SimpleGraph V} {p q A : Finset V} {r : V}

/-- 隣接する v,w で v が空、w と三枚の葉 a,b,c が占有なら、
    三跳躍で v,w を空のままにできる。a は w、b は v、c は w の葉。
    実際には葉でなくても、必要な辺さえあればよい。 -/
theorem spread {v w a b c : V} (vw : G.Adj v w)
    (aw : G.Adj a w) (bv : G.Adj b v) (cw : G.Adj c w)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (bw : b ≠ w)
    (hv : v ∉ p) (hw : w ∈ p) (ha : a ∈ p) (hb : b ∈ p) (hc : c ∈ p) :
    ∃ p₁ p₂, Jump G p p₁ ∧ Jump G p₁ p₂ ∧
      Jump G p₂ (((p.erase w).erase b).erase c) := by
  let p₁ := insert v ((p.erase a).erase w)
  let p₂ := insert w ((p₁.erase b).erase v)
  have av : a ≠ v := by grind
  have wv := vw.ne'
  have wa := aw.ne'
  have wc := cw.ne'
  refine ⟨p₁, p₂, ⟨a,w,v,aw,vw.symm,ha,hw,hv,rfl⟩,
    ⟨b,v,w,bv,vw,?_,?_,?_,rfl⟩, ⟨c,w,a,cw,aw.symm,?_,?_,?_,?_⟩⟩
  all_goals try simp only [p₁, p₂, mem_erase, mem_insert]; grind
  ext i
  simp only [p₁, p₂, mem_erase, mem_insert]
  grind

/-- N は支えの閉近傍。跳躍の中点が外にあれば費用は変化しない。 -/
structure LocalBound (G : SimpleGraph V) where
  S : Set V
  φ : Finset V → ℚ
  unchanged : ∀ {P Q}, (∀ x ∈ S, x ∈ P ↔ x ∈ Q) → φ P = φ Q
  jump : ∀ {P Q}, Jump G P Q → φ Q ≤ φ P + 1

def LocalBound.N (d : LocalBound G) (v : V) : Prop :=
  v ∈ d.S ∨ ∃ w ∈ d.S, G.Adj v w

/-- 閉近傍が互いに交わらなければ、全ての局所費用の和で一手を一回だけ払う。 -/
theorem assemble (d : I → LocalBound G) (s : Finset I)
    (apart : ∀ v i, i ∈ s → ∀ j, j ∈ s → (d i).N v → (d j).N v → i = j)
    (outside : ∀ i ∈ s, ¬ (d i).N r)
    {k : ℕ} (play : Play G A r p q k) :
    ∑ i ∈ s, (d i).φ q ≤ (∑ i ∈ s, (d i).φ p) + k := by
  have far : ∀ i ∈ s, ∀ a ∈ (d i).S, a ≠ r ∧ ¬ G.Adj r a := by
    intro i hi a ha
    exact ⟨fun eq => outside i hi (.inl (eq ▸ ha)),
      fun adj => outside i hi (.inr ⟨a,ha,adj⟩)⟩
  induction play with
  | nil => simp
  | @jump p q j _ =>
    have paid := fun i => (d i).jump j
    obtain ⟨a,b,c,ab,bc,_,_,_,rfl⟩ := j
    have off : ∀ i ∈ s, ¬ (d i).N b →
        (d i).φ (insert c ((p.erase a).erase b)) = (d i).φ p := by
      intro i _ hn
      apply (d i).unchanged
      intro x hx
      have xa : x ≠ a := fun e => hn (.inr ⟨a,e ▸ hx,ab.symm⟩)
      have xb : x ≠ b := fun e => hn (.inl (e ▸ hx))
      have xc : x ≠ c := fun e => hn (.inr ⟨c,e ▸ hx,bc⟩)
      simp [xa,xb,xc]
    by_cases hit : ∃ i ∈ s, (d i).N b
    · obtain ⟨i,hi,hn⟩ := hit
      rw [← sum_erase_add _ _ hi, ← sum_erase_add _ (fun j => (d j).φ p) hi]
      have same := sum_congr (rfl : s.erase i = s.erase i) (fun j hj =>
        off j (mem_of_mem_erase hj) (fun h => (mem_erase.mp hj).1
          (apart b j (mem_of_mem_erase hj) i hi h hn)))
      rw [same]
      simpa [add_assoc] using add_le_add_right (paid i) (∑ j ∈ s.erase i, (d j).φ p)
    · push Not at hit
      rw [sum_congr rfl (fun i hi => off i hi (hit i hi))]
      simp
  | append _ _ a b => push_cast; linarith
  | fill | clear | pair | slide =>
    refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right (Nat.cast_nonneg _))
    apply sum_congr rfl
    intro i hi
    apply (d i).unchanged
    intro x hx
    obtain ⟨ne,na⟩ := far i hi x hx
    simp only [mem_insert, mem_erase]
    grind

end Separate29

#print axioms Separate29.spread
#print axioms Separate29.assemble
