import FixedHeadSound

namespace Gale.FixedHeads

def stored (seed : Family) (T P : Nat) (a b c : Nat) : Nat :=
  if c<T then seed a b c else P*((c-T)/P) + seed a b (T+(c-T)%P)

theorem stored_shift (seed : Family) (T P a b c : Nat) (hp : 0<P) (hc : T≤c) :
    stored seed T P a b (c+P)=stored seed T P a b c+P := by
  have eq : c+P-T=c-T+P := by omega
  simp [stored,show ¬c<T by omega,show ¬c+P<T by omega,eq,Nat.add_div_right _ hp,Nat.mul_succ]
  omega

def inBand (D u v : Nat) := u≤v+D ∧ v≤u+D

theorem uniform_band (f : Family) (T P D B : Nat) (hp : 0<P)
    (shift : ∀ a≤B, ∀ b≤B, ∀ c≥T, f a b (c+P)=f a b c+P)
    (base : ∀ a≤B, ∀ b≤B, ∀ c<T+P, inBand D c (f a b c)) :
    ∀ a≤B, ∀ b≤B, ∀ c, inBand D c (f a b c) := by
  intro a ha b hb c
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    by_cases h : c<T+P
    · exact base a ha b hb c h
    · have v := ih (c-P) (by omega)
      have s := shift a ha b hb (c-P) (by omega)
      rw [show c-P+P=c by omega] at s
      unfold inBand at *
      omega

private theorem mark_shift {f : Family} {T P B : Nat} (ht : 0<T)
    (shift : ∀ a≤B, ∀ b≤B, ∀ c≥T, f a b (c+P)=f a b c+P)
    {a b c d : Nat} (ha : a≤B) (hb : b≤B) (hc : T≤c) (hd : T≤d) :
    marked f a b (c+P) (d+P)=marked f a b c d := by
  by_cases empty : a+b=0
  · simp only [marked,ite_eq_left empty,
      beq_eq_false_iff_ne.mpr (show c≠0 by omega),beq_eq_false_iff_ne.mpr (show d≠0 by omega),
      beq_eq_false_iff_ne.mpr (show c+P≠0 by omega),beq_eq_false_iff_ne.mpr (show d+P≠0 by omega)]
  · simp only [marked,ite_eq_right empty,shift a ha b hb c hc]
    exact Bool.eq_iff_iff.mpr (by simp)

private theorem hit_shift {f : Family} {T P B : Nat} (ht : 0<T)
    (shift : ∀ a≤B, ∀ b≤B, ∀ c≥T, f a b (c+P)=f a b c+P)
    {a b c d : Nat} (ha : a≤B) (hb : b≤B) (hc : T≤c) (hd : T≤d) :
    headHit f a b (c+P) (d+P)=headHit f a b c d := by
  apply Bool.eq_iff_iff.mpr
  rw [hit_iff,hit_iff]
  constructor
  · rintro (⟨i,hi,yes⟩|⟨j,hj,yes⟩)
    · exact Or.inl ⟨i,hi,(mark_shift (a:=i) ht shift (by omega) hb hc hd).symm.trans yes⟩
    · exact Or.inr ⟨j,hj,(mark_shift (b:=j) ht shift ha (by omega) hc hd).symm.trans yes⟩
  · rintro (⟨i,hi,yes⟩|⟨j,hj,yes⟩)
    · exact Or.inl ⟨i,hi,(mark_shift (a:=i) ht shift (by omega) hb hc hd).trans yes⟩
    · exact Or.inr ⟨j,hj,(mark_shift (b:=j) ht shift ha (by omega) hc hd).trans yes⟩

private theorem shifted_check {f : Family} {T P B : Nat} (ht : 0<T)
    (shift : ∀ a≤B, ∀ b≤B, ∀ c≥T, f a b (c+P)=f a b c+P)
    {a b c d : Nat} (ha : a≤B) (hb : b≤B) (hc : T≤c) (hd : T≤d) :
    localCheck f a b (c+P) (d+P) = localCheck f a b c d := by
  have nonterminal (u v : Nat) (hu : 0<u) (hv : 0<v) : terminal ⟨a,b,u,v⟩=false :=
    (terminal_eq_false _).mpr (by simp [Terminal,piles,List.countP_cons,hu,hv]; omega)
  simp only [localCheck,mark_shift ht shift ha hb hc hd,mark_shift ht shift ha hb hd hc,
    hit_shift ht shift ha hb hc hd,shift a ha b hb c hc,shift a ha b hb d hd,
    nonterminal c d (by omega) (by omega),nonterminal (c+P) (d+P) (by omega) (by omega),
    Nat.add_lt_add_iff_right]

private theorem outside_check {f : Family} {D B : Nat}
    (band : ∀ a≤B, ∀ b≤B, ∀ c, inBand D c (f a b c))
    {a b c d : Nat} (ha : a≤B) (hb : b≤B) (heads : 0<a+b) (far : ¬inBand D c d) :
    localCheck f a b c d = true := by
  have cB := band a ha b hb c
  have dB := band a ha b hb d
  unfold inBand at cB dB far
  have neq : d≠f a b c := by omega
  have neq' : c≠f a b d := by omega
  have hot : f a b c < d ∨ f a b d < c := by omega
  have active : terminal ⟨a,b,c,d⟩ = false := by
    apply (terminal_eq_false _).mpr
    rcases (show 0<a ∨ 0<b by omega) with h|h <;>
      rcases (show 0<c ∨ 0<d by omega) with v|v <;> simp [Terminal,piles,List.countP_cons,h,v] <;> omega
  simp only [localCheck,marked,ite_eq_right (show a+b≠0 by omega),beq_eq_false_iff_ne.mpr neq,
    beq_eq_false_iff_ne.mpr neq',active,Bool.false_eq_true,↓reduceIte,Bool.false_beq,Bool.not_false,
    Bool.true_and,Bool.or_eq_true,decide_eq_true_eq]
  exact Or.inl hot

theorem periodic_sound (f : Family) (T P D B : Nat) (ht : 0<T) (hp : 0<P)
    (shift : ∀ a≤B, ∀ b≤B, ∀ c≥T, f a b (c+P)=f a b c+P)
    (smallBand : ∀ a≤B, ∀ b≤B, ∀ c<T+P, inBand D c (f a b c))
    (cells : ∀ a≤B, ∀ b≤B, 0<a+b → ∀ c<T+P+D, ∀ d<T+P+D,
      inBand D c d → localCheck f a b c d = true)
    (x : Pos) : x.a≤B → x.b≤B → (marked f x.a x.b x.c x.d = true ↔ Losing x) := by
  apply sound f B _ x
  intro a ha b hb heads c
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    intro d
    by_cases band : inBand D c d
    · by_cases h : c<T+P ∨ d<T+P
      · have pair := band
        unfold inBand at pair
        exact cells a ha b hb heads c (by omega) d (by omega) band
      · have same := shifted_check ht shift ha hb (c:=c-P) (d:=d-P) (by omega) (by omega)
        rw [show c-P+P=c by omega, show d-P+P=d by omega] at same
        exact same.trans (ih (c-P) (by omega) (d-P))
    · exact outside_check (uniform_band f T P D B hp shift smallBand) ha hb heads band

#print axioms periodic_sound
end Gale.FixedHeads
