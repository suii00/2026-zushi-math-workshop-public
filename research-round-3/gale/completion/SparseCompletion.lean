import GaleLowerBound

namespace Gale.SparseCompletion

abbrev Rows := Nat → Nat → Nat → Nat

/-- A row stores its unique losing fourth heap, or a value above the box.
When the first three heaps are empty, every fourth heap is terminal. -/
def marked (r : Rows) (x : Pos) : Bool :=
  x.a + x.b + x.c == 0 || x.d == r x.a x.b x.c

def lateralMoves (x : Pos) : List Pos :=
  (List.range x.a).map (fun a => ⟨a, x.b, x.c, x.d⟩) ++
  (List.range x.b).map (fun b => ⟨x.a, b, x.c, x.d⟩) ++
  (List.range x.c).map (fun c => ⟨x.a, x.b, c, x.d⟩)

def bounded (B : Nat) (x : Pos) : Prop := x.a ≤ B ∧ x.b ≤ B ∧ x.c ≤ B ∧ x.d ≤ B

private instance (x : Pos) : Decidable (Terminal x) := by unfold Terminal; infer_instance

/-- Below the proposed losing height, each unmarked cell needs a marked
lateral successor. Above that height, lowering the fourth heap suffices. -/
def cellValid (r : Rows) (x : Pos) : Bool :=
  if Terminal x then marked r x
  else if marked r x then !(lateralMoves x).any (marked r)
  else decide (r x.a x.b x.c < x.d) || (lateralMoves x).any (marked r)

private theorem raw_iff (x y : Pos) :
    RawDecrease x y ↔ y ∈ lateralMoves x ∨ ∃ d < x.d, y = ⟨x.a, x.b, x.c, d⟩ := by
  simp [RawDecrease, lateralMoves, eq_comm, or_assoc]

private theorem bounded_move {B : Nat} {x y : Pos} (hx : bounded B x)
    (hm : Move x y) : bounded B y := by
  obtain ⟨ha, hb, hc, hd⟩ := hx
  rcases hm.2 with ⟨_, hi, rfl⟩ | ⟨_, hi, rfl⟩ | ⟨_, hi, rfl⟩ | ⟨_, hi, rfl⟩ <;>
    simp only [bounded] <;> omega

private theorem nonempty_fixed {x : Pos} (hn : ¬ Terminal x) : x.a + x.b + x.c ≠ 0 := by
  obtain ⟨a, b, c, d⟩ := x
  intro h
  have ha : a = 0 := by change a + b + c = 0 at h; omega
  have hb : b = 0 := by change a + b + c = 0 at h; omega
  have hc : c = 0 := by change a + b + c = 0 at h; omega
  subst a; subst b; subst c
  cases d <;> simp [Terminal, piles] at hn

/-- Every bounded label produced by a valid row certificate coincides
with the archived, well-founded legal-move definition of losing. -/
theorem sparse_completion_sound (B : Nat) (r : Rows)
    (hcheck : ∀ x, bounded B x → cellValid r x = true)
    (x : Pos) : bounded B x → (marked r x = true ↔ Losing x) := by
  induction x using (measure mass).wf.induction with
  | h x ih =>
    intro hx
    have check := hcheck x hx
    by_cases ht : Terminal x
    · have result : marked r x = true := by simpa [cellValid, ht] using check
      exact ⟨fun _ => (Losing_unfold x).2 (Or.inl ht), fun _ => result⟩
    have hpos := nonempty_fixed ht
    by_cases hp : marked r x = true
    · have hrow : x.d = r x.a x.b x.c := by
        simpa only [marked, Bool.or_eq_true, beq_iff_eq, hpos, false_or] using hp
      have hlat : (lateralMoves x).any (marked r) = false := by
        simpa [cellValid, ht, hp] using check
      refine ⟨fun _ => (Losing_unfold x).2 (Or.inr ?_), fun _ => hp⟩
      intro y hlt hm hy
      have hmark := (ih y hlt (bounded_move hx hm)).2 hy
      rcases (raw_iff x y).1 hm.2 with h | ⟨d, hd, rfl⟩
      · have : (lateralMoves x).any (marked r) = true := List.any_eq_true.mpr ⟨y, h, hmark⟩
        simp [hlat] at this
      · have : d = r x.a x.b x.c := by
          simpa only [marked, Bool.or_eq_true, beq_iff_eq, hpos, false_or] using hmark
        omega
    · have hn : marked r x = false := by simpa using hp
      have hwin : r x.a x.b x.c < x.d ∨ (lateralMoves x).any (marked r) = true := by
        simpa [cellValid, ht, hn] using check
      have hex : ∃ y, Move x y ∧ marked r y = true := by
        rcases hwin with hdown | hlateral
        · exact ⟨⟨x.a, x.b, x.c, r x.a x.b x.c⟩,
            ⟨ht, (raw_iff _ _).2 (Or.inr ⟨_, hdown, rfl⟩)⟩, by simp [marked]⟩
        · obtain ⟨y, hmem, hym⟩ := List.any_eq_true.mp hlateral
          exact ⟨y, ⟨ht, (raw_iff _ _).2 (Or.inl hmem)⟩, hym⟩
      obtain ⟨y, hmove, hym⟩ := hex
      have hlt := mass_lt_of_move hmove
      have hlose := (ih y hlt (bounded_move hx hmove)).1 hym
      refine ⟨fun hf => False.elim (hp hf), fun hl => ?_⟩
      rcases (Losing_unfold x).1 hl with ht' | hall
      · exact False.elim (ht ht')
      · exact False.elim (hall y hlt hmove hlose)

/-- Check a finite certificate using only four bounded loops, first-three
heap moves, and one stored natural number for each triple. -/
def checkBox (B : Nat) (r : Rows) : Bool :=
  let indices := List.range (B + 1)
  indices.all fun a => indices.all fun b => indices.all fun c =>
    indices.all fun d => cellValid r ⟨a, b, c, d⟩

theorem checkBox_sound {B : Nat} {r : Rows} (hcheck : checkBox B r = true)
    (x : Pos) (hx : bounded B x) : marked r x = true ↔ Losing x := by
  apply sparse_completion_sound B r _ x hx
  intro y hy
  obtain ⟨a, b, c, d⟩ := y
  simp only [checkBox, List.all_eq_true, List.mem_range] at hcheck
  obtain ⟨ha, hb, hc, hd⟩ := hy
  exact hcheck a (Nat.lt_succ_of_le ha) b (Nat.lt_succ_of_le hb)
    c (Nat.lt_succ_of_le hc) d (Nat.lt_succ_of_le hd)


/-- A height is forbidden when reducing one of the first three heaps
(at the same fourth height) can reach an actual losing position. -/
def forbidden (a b c d : Nat) : Prop :=
  ∃ y ∈ lateralMoves ⟨a,b,c,d⟩, Losing y

/-- For any triple with its first two heaps positive, the least non-forbidden
height, whenever exhibited, characterizes all genuine losing completions. -/
theorem losing_iff_mex {a b c m : Nat} (ha : 0 < a) (hb : 0 < b)
    (hfree : ¬ forbidden a b c m) (hsmall : ∀ k < m, forbidden a b c k)
    (d : Nat) : Losing ⟨a,b,c,d⟩ ↔ d = m := by
  have hactive (k : Nat) : ¬ Terminal ⟨a,b,c,k⟩ := by
    simp [Terminal, piles, List.countP_cons, ha, hb]
  have lowerWins (k : Nat) (hk : k < m) : ¬ Losing ⟨a,b,c,k⟩ := by
    obtain ⟨y, hmem, hy⟩ := hsmall k hk
    have hmove : Move ⟨a,b,c,k⟩ y := ⟨hactive k, (raw_iff _ _).2 (Or.inl hmem)⟩
    intro hlose
    have hall := ((Losing_unfold _).1 hlose).resolve_left (hactive k)
    exact hall y (mass_lt_of_move hmove) hmove hy
  have hm : Losing ⟨a,b,c,m⟩ := by
    apply (Losing_unfold _).2
    right
    intro y _ hmove hy
    rcases (raw_iff _ _).1 hmove.2 with hmem | ⟨k, hk, rfl⟩
    · exact hfree ⟨y, hmem, hy⟩
    · exact lowerWins k hk hy
  refine ⟨fun hd => ?_, fun h => h ▸ hm⟩
  rcases Nat.lt_trichotomy d m with hlt | heq | hgt
  · exact False.elim (lowerWins d hlt hd)
  · exact heq
  · have hmove : Move ⟨a,b,c,d⟩ ⟨a,b,c,m⟩ :=
      ⟨hactive d, (raw_iff _ _).2 (Or.inr ⟨m, hgt, rfl⟩)⟩
    have hall := ((Losing_unfold _).1 hd).resolve_left (hactive d)
    exact False.elim (hall _ (mass_lt_of_move hmove) hmove hm)

#print axioms losing_iff_mex

#print axioms checkBox_sound

end Gale.SparseCompletion
