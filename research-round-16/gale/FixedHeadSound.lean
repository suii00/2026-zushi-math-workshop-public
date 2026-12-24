import GaleLowerBound

namespace Gale.FixedHeads

abbrev Family := Nat → Nat → Nat → Nat

def marked (f : Family) (a b c d : Nat) : Bool :=
  if a+b=0 then c==0 || d==0 else d==f a b c

def headHit (f : Family) (a b c d : Nat) : Bool :=
  (List.range a).any (fun i => marked f i b c d) ||
  (List.range b).any (fun j => marked f a j c d)

theorem hit_iff (f : Family) (a b c d : Nat) : headHit f a b c d = true ↔
    (∃ i<a, marked f i b c d = true) ∨ (∃ j<b, marked f a j c d = true) := by
  simp [headHit,List.any_eq_true]

def localCheck (f : Family) (a b c d : Nat) : Bool :=
  (marked f a b c d == marked f a b d c) &&
  (if terminal ⟨a,b,c,d⟩ then marked f a b c d
   else if marked f a b c d then !headHit f a b c d
   else decide (d>f a b c) || decide (c>f a b d) || headHit f a b c d)

private theorem axis (c d : Nat) : Losing ⟨0,0,c,d⟩ ↔ c=0 ∨ d=0 := by
  cases c with
  | zero => exact ⟨fun _ => Or.inl rfl, fun _ => (Losing_unfold _).mpr (Or.inl (by cases d <;> simp [Terminal,piles]))⟩
  | succ c =>
    cases d with
    | zero => exact ⟨fun _ => Or.inr rfl, fun _ => (Losing_unfold _).mpr (Or.inl (by simp [Terminal,piles]))⟩
    | succ d =>
      have active : ¬ Terminal ⟨0,0,c+1,d+1⟩ := by simp [Terminal,piles]
      have mv : Move ⟨0,0,c+1,d+1⟩ ⟨0,0,0,d+1⟩ :=
        ⟨active,Or.inr (Or.inr (Or.inl ⟨0,Nat.zero_lt_succ c,rfl⟩))⟩
      have lose : Losing ⟨0,0,0,d+1⟩ := (Losing_unfold _).mpr (Or.inl (by simp [Terminal,piles]))
      simp only [Nat.succ_ne_zero,false_or,iff_false]
      exact fun h => (((Losing_unfold _).mp h).resolve_left active) _ (mass_lt_of_move mv) mv lose

/-- Local row checks on every pair of tail heights imply correctness for
    the original stop-at-one game, even at the exceptional zero-head axes. -/
theorem sound (f : Family) (B : Nat)
    (law : ∀ a≤B, ∀ b≤B, 0<a+b → ∀ c d, localCheck f a b c d = true)
    (x : Pos) : x.a≤B → x.b≤B → (marked f x.a x.b x.c x.d = true ↔ Losing x) := by
  induction x using (measure mass).wf.induction with
  | h x ih =>
    rcases x with ⟨a,b,c,d⟩
    dsimp only at ih ⊢
    intro ha hb
    by_cases empty : a+b=0
    · obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp empty
      simpa [marked] using (axis c d).symm
    have nz : 0<a+b := by omega
    have ne : ¬(a=0 ∧ b=0) := by omega
    have check := law a ha b hb nz c d
    have rev (u v : Nat) : marked f a b u v = marked f a b v u := by
      have ok := law a ha b hb nz u v
      simp only [localCheck,Bool.and_eq_true,beq_iff_eq] at ok
      exact ok.1
    simp only [localCheck,Bool.and_eq_true] at check
    have result := check.2
    by_cases ht : Terminal ⟨a,b,c,d⟩
    · have mark : marked f a b c d = true := by simpa [(terminal_eq_true _).mpr ht] using result
      exact ⟨fun _ => (Losing_unfold _).mpr (Or.inl ht),fun _ => mark⟩
    have on : terminal ⟨a,b,c,d⟩ = false := (terminal_eq_false _).mpr ht
    simp only [on,Bool.false_eq_true,↓reduceIte] at result
    by_cases cold : marked f a b c d = true
    · have nohit : headHit f a b c d = false := by simpa [cold] using result
      have eq : d=f a b c := by simpa [marked,empty,ne] using cold
      have inv : c=f a b d := by rw [rev] at cold; simpa [marked,empty,ne] using cold
      refine ⟨fun _ => (Losing_unfold _).mpr (Or.inr ?_),fun _ => cold⟩
      intro y hy hm lose
      rcases hm.2 with ⟨i,hi,rfl⟩|⟨j,hj,rfl⟩|⟨u,hu,rfl⟩|⟨v,hv,rfl⟩
      · have yes := (ih _ hy (by dsimp at hi ⊢; omega) hb).mpr lose
        have := (hit_iff _ _ _ _ _).mpr (Or.inl ⟨i,hi,yes⟩)
        simp [nohit] at this
      · have yes := (ih _ hy ha (by dsimp at hj ⊢; omega)).mpr lose
        have := (hit_iff _ _ _ _ _).mpr (Or.inr ⟨j,hj,yes⟩)
        simp [nohit] at this
      · have yes := (ih _ hy ha hb).mpr lose
        change marked f a b u d = true at yes
        rw [rev] at yes
        simp only [marked,ite_eq_right empty,beq_iff_eq] at yes
        dsimp at hu; omega
      · have yes := (ih _ hy ha hb).mpr lose
        simp only [marked,ite_eq_right empty,beq_iff_eq] at yes
        dsimp at hv; omega
    · have hot : d>f a b c ∨ c>f a b d ∨ headHit f a b c d=true := by
        simpa [cold,or_assoc] using result
      have move : ∃ y, Move ⟨a,b,c,d⟩ y ∧ marked f y.a y.b y.c y.d = true ∧ y.a≤B ∧ y.b≤B := by
        rcases hot with high|high|hit
        · exact ⟨⟨a,b,c,f a b c⟩,⟨ht,Or.inr (Or.inr (Or.inr ⟨_,high,rfl⟩))⟩,by simp [marked,ne],ha,hb⟩
        · have yes : marked f a b (f a b d) d = true := by rw [rev]; simp [marked,ne]
          exact ⟨⟨a,b,f a b d,d⟩,⟨ht,Or.inr (Or.inr (Or.inl ⟨_,high,rfl⟩))⟩,yes,ha,hb⟩
        · rcases (hit_iff _ _ _ _ _).mp hit with ⟨i,hi,yes⟩|⟨j,hj,yes⟩
          · exact ⟨⟨i,b,c,d⟩,⟨ht,Or.inl ⟨i,hi,rfl⟩⟩,yes,by dsimp;omega,hb⟩
          · exact ⟨⟨a,j,c,d⟩,⟨ht,Or.inr (Or.inl ⟨j,hj,rfl⟩)⟩,yes,ha,by dsimp;omega⟩
      obtain ⟨y,hm,yes,h1,h2⟩ := move
      have bad := (ih y (mass_lt_of_move hm) h1 h2).mp yes
      exact ⟨fun yes => (cold yes).elim,fun lose => ((((Losing_unfold _).mp lose).resolve_left ht) _
        (mass_lt_of_move hm) hm bad).elim⟩

#print axioms sound
end Gale.FixedHeads
