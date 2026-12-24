import ExactPeriod

namespace CircularNim.FullGame

/-- A position of the unrestricted three-pile game. The middle pile in the
path is numbered 0 in the original paper and is the first field here. -/
structure Position where
  center : Nat
  left : Nat
  right : Nat

def total (p : Position) : Nat := p.center + p.left + p.right

/-- The five hyperedges are {0}, {1}, {2}, {0,1}, and {0,2}. Every chosen
coordinate strictly decreases; the other coordinates stay fixed. -/
inductive Move : Position → Position → Prop
  | center (h : s' < s) : Move ⟨s,i,c⟩ ⟨s',i,c⟩
  | left (h : j < i) : Move ⟨s,i,c⟩ ⟨s,j,c⟩
  | right (h : k < c) : Move ⟨s,i,c⟩ ⟨s,i,k⟩
  | centerLeft (hs : s' < s) (hi : j < i) : Move ⟨s,i,c⟩ ⟨s',j,c⟩
  | centerRight (hs : s' < s) (hc : k < c) : Move ⟨s,i,c⟩ ⟨s',i,k⟩

theorem Move.decreases {p q} (h : Move p q) : total q < total p := by
  cases h <;> simp only [total] <;> omega

def Reaches (f : Position → Nat) (p : Position) (v : Nat) : Prop :=
  ∃ q, Move p q ∧ f q = v

def IsSG (f : Position → Nat) : Prop :=
  ∀ p, ¬ Reaches f p (f p) ∧ ∀ v < f p, Reaches f p v

/-- If the number n is absent, a least missing number exists at or below n. -/
private theorem least_missing (P : Nat → Prop) (n : Nat) (hn : ¬P n) :
    ∃ v ≤ n, ¬P v ∧ ∀ w < v, P w := by
  classical
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∃ w < n, ¬P w
    · obtain ⟨w,hw,absent⟩ := h
      obtain ⟨v,hv,rest⟩ := ih w hw absent
      exact ⟨v,by omega,rest⟩
    · refine ⟨n, by omega, hn, ?_⟩
      intro w hw
      exact Classical.byContradiction fun absent => h ⟨w,hw,absent⟩

private abbrev Earlier (p : Position) :=
  ∀ q, total q < total p → Fin (total q+1)

private def EarlierReaches (p : Position) (f : Earlier p) (v : Nat) : Prop :=
  ∃ q, ∃ h : Move p q, (f q h.decreases).val = v

/-- Every earlier value is bounded by its own total. Thus the current total
is missing among options, and the least missing value is bounded as well. -/
private theorem step_exists (p : Position) (f : Earlier p) :
    ∃ x : Fin (total p+1), ¬EarlierReaches p f x.val ∧
      ∀ v < x.val, EarlierReaches p f v := by
  have missing : ¬EarlierReaches p f (total p) := by
    rintro ⟨q,h,eq⟩
    have bound := (f q h.decreases).isLt
    have strict := h.decreases
    omega
  obtain ⟨v,hv,hm,cover⟩ := least_missing _ _ missing
  exact ⟨⟨v,by omega⟩,hm,cover⟩

private noncomputable def step (p : Position) (f : Earlier p) : Fin (total p+1) :=
  Classical.choose (step_exists p f)

private noncomputable def boundedSG (p : Position) : Fin (total p+1) :=
  (measure total).wf.fix (C := fun q => Fin (total q+1)) step p

private theorem boundedSG_eq (p : Position) :
    boundedSG p = step p (fun q _ => boundedSG q) :=
  WellFounded.fix_eq (measure total).wf step p

/-- Sprague–Grundy function on all triples, constructed by recursion on total stones. -/
noncomputable def sg (p : Position) : Nat := (boundedSG p).val

theorem sg_isSG : IsSG sg := by
  intro p
  let prior : Earlier p := fun q _ => boundedSG q
  have h := Classical.choose_spec (step_exists p prior)
  have e : boundedSG p = step p prior := boundedSG_eq p
  have same (v : Nat) : EarlierReaches p prior v ↔ Reaches sg p v := by
    constructor <;> rintro ⟨q,hq,eq⟩ <;> exact ⟨q,hq,eq⟩
  have m : ¬EarlierReaches p prior (boundedSG p).val ∧
      ∀ v < (boundedSG p).val, EarlierReaches p prior v := by
    rw [e]
    exact h
  exact ⟨fun bad => m.1 ((same _).mpr bad), fun v hv => (same v).mp (m.2 v hv)⟩

theorem sg_le_total (p : Position) : sg p ≤ total p := by
  have h := (boundedSG p).isLt
  unfold sg
  omega

theorem sg_unique {f : Position → Nat} (hf : IsSG f) (p : Position) : f p = sg p := by
  induction p using (measure total).wf.induction with
  | h p ih =>
    have reaches : ∀ v, Reaches f p v ↔ Reaches sg p v := by
      intro v
      constructor
      · rintro ⟨q,h,eq⟩
        exact ⟨q,h,(ih q h.decreases).symm.trans eq⟩
      · rintro ⟨q,h,eq⟩
        exact ⟨q,h,(ih q h.decreases).trans eq⟩
    obtain ⟨fmiss,fcover⟩ := hf p
    obtain ⟨gmiss,gcover⟩ := sg_isSG p
    by_cases h : f p < sg p
    · exact False.elim (fmiss ((reaches _).mpr (gcover _ h)))
    · by_cases k : sg p < f p
      · exact False.elim (gmiss ((reaches _).mp (fcover _ k)))
      · omega

/-- On center-zero and center-one positions the five edges give exactly the
restricted value-reachability relation used by the period certificate. -/
theorem reaches_restricted (f : Position → Nat) {s i c v : Nat} (hs : s < 2) :
    Reaches f ⟨s,i,c⟩ v ↔ Reach (fun a b d => f ⟨a,b,d⟩) s i c v := by
  constructor
  · rintro ⟨q,h,eq⟩
    cases h with
    | center h =>
      rename_i u
      have e : u = 0 := by omega
      subst u
      exact Or.inr (Or.inr ⟨by omega, Or.inl ⟨i,by omega,eq⟩⟩)
    | left h => exact Or.inl ⟨_,h,eq⟩
    | right h => exact Or.inr (Or.inl ⟨_,h,eq⟩)
    | centerLeft h j =>
      rename_i u w
      have e : u = 0 := by omega
      subst u
      exact Or.inr (Or.inr ⟨by omega, Or.inl ⟨_,by omega,eq⟩⟩)
    | centerRight h k =>
      rename_i u w
      have e : u = 0 := by omega
      subst u
      exact Or.inr (Or.inr ⟨by omega, Or.inr ⟨_,by omega,eq⟩⟩)
  · rintro (⟨j,h,eq⟩ | ⟨k,h,eq⟩ | ⟨rfl,⟨j,h,eq⟩ | ⟨k,h,eq⟩⟩)
    · exact ⟨_,Move.left h,eq⟩
    · exact ⟨_,Move.right h,eq⟩
    · by_cases hj : j = i
      · subst j; exact ⟨_,Move.center (by decide),eq⟩
      · exact ⟨_,Move.centerLeft (by decide) (by omega),eq⟩
    · by_cases hk : k = c
      · subst k; exact ⟨_,Move.center (by decide),eq⟩
      · exact ⟨_,Move.centerRight (by decide) (by omega),eq⟩

theorem restriction {f : Position → Nat} (hf : IsSG f) :
    IsGrundy (fun s i c => f ⟨s,i,c⟩) := by
  intro s hs i _ c
  obtain ⟨miss,cover⟩ := hf ⟨s,i,c⟩
  exact ⟨fun h => miss ((reaches_restricted f hs).mpr h),
    fun v hv => (reaches_restricted f hs).mp (cover v hv)⟩

theorem agrees_with_certificate {s i c : Nat} (hs : s < 2) (hi : i < 25) :
    sg ⟨s,i,c⟩ = value s i c :=
  grundy_unique (restriction sg_isSG) candidate_is_grundy s i c hs hi

/-- Signed deficit from the publication, defined on every position. -/
def signedDeficit (f : Position → Nat) (p : Position) : Int :=
  (total p : Int) - (f p : Int)

theorem signed_witness_for_every_sg {f : Position → Nat} (hf : IsSG f) (t : Nat) :
    signedDeficit f ⟨1,24,508+96*t⟩ = 2 ∧
    signedDeficit f ⟨1,24,540+96*t⟩ = 6 := by
  obtain ⟨h1,h2⟩ := infinite_witness (restriction hf) t
  dsimp only [deficit] at h1 h2
  dsimp only [signedDeficit, total]
  omega

theorem signedDeficit_nonneg {f : Position → Nat} (hf : IsSG f) (p : Position) :
    0 ≤ signedDeficit f p := by
  have bound := sg_le_total p
  rw [signedDeficit, sg_unique hf p]
  omega

private theorem equal_deficit_iff_additive (f : Position → Nat) (i c p : Nat) :
    signedDeficit f ⟨1,i,c+p⟩ = signedDeficit f ⟨1,i,c⟩ ↔
    f ⟨1,i,c+p⟩ = f ⟨1,i,c⟩ + p := by
  dsimp only [signedDeficit,total]
  omega

/-- Exact period and exact first index for the signed deficit of the full game. -/
theorem exact_signed_period {f : Position → Nat} (hf : IsSG f) :
    (∀ c ≥ 410, signedDeficit f ⟨1,24,c+96⟩ = signedDeficit f ⟨1,24,c⟩) ∧
    signedDeficit f ⟨1,24,409+96⟩ ≠ signedDeficit f ⟨1,24,409⟩ ∧
    ∀ p T, (∀ c ≥ T, 24 ≤ c →
      signedDeficit f ⟨1,24,c+p⟩ = signedDeficit f ⟨1,24,c⟩) → 96 ∣ p := by
  refine ⟨fun c hc => (equal_deficit_iff_additive ..).mpr
    (additive_period_from_410 (restriction hf) hc), ?_, ?_⟩
  · exact fun eq => additive_period_fails_at_409 (restriction hf)
      ((equal_deficit_iff_additive ..).mp eq)
  · intro p T hp
    apply eventual_additive_period_multiple (restriction hf) (threshold := max T 24)
    intro c hc
    exact (equal_deficit_iff_additive ..).mp (hp c (by omega) (by omega))

/-- Even with the source's domain condition, left ≤ right, arbitrarily far
pairs of valid positions at distance 32 have different signed deficits. -/
theorem no_signed_period_for_every_sg {f : Position → Nat} (hf : IsSG f) :
    ¬ ∃ T, ∀ c ≥ T, 24 ≤ c →
      signedDeficit f ⟨1,24,c+32⟩ = signedDeficit f ⟨1,24,c⟩ := by
  rintro ⟨T,h⟩
  obtain ⟨a,b⟩ := signed_witness_for_every_sg hf T
  have eq := h (508+96*T) (by omega) (by omega)
  have index : 508+96*T+32 = 540+96*T := by omega
  rw [index,b,a] at eq
  contradiction

theorem boros_full_game_counterexample :
    2^4 < 24 ∧ 24 < 2^5 ∧ 24%2 = 0 ∧ IsSG sg ∧
    ¬ ∃ T, ∀ c ≥ T, 24 ≤ c →
      signedDeficit sg ⟨1,24,c+2^5⟩ = signedDeficit sg ⟨1,24,c⟩ :=
  ⟨by decide, by decide, by decide, sg_isSG, no_signed_period_for_every_sg sg_isSG⟩

#print axioms sg_isSG
#print axioms signed_witness_for_every_sg
#print axioms boros_full_game_counterexample
#print axioms exact_signed_period

end CircularNim.FullGame
