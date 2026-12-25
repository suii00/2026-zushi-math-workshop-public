module

public import EdgeLoss.Game
public import EdgeLoss.TreeWords

@[expose] public section

/-!
# Checking local jump certificates

The host graph is on the disjoint sum of the local and exterior vertices.
Only the local graph and the transcript are needed for computation. A provider
for the resulting word can prepare each request by actual exterior jumps.
-/

namespace EdgeLoss.TreeReplay

open Finset Relation Sum TreeWords

variable {V W : Type}

/-- The child in a one-site request belongs to the transcript. The provider
is free to choose the exterior vertices anew for each letter. -/
inductive Move (V : Type)
  | jump (a b c : V)
  | fill
  | send (y : V)
  | emit
  | receive (y : V)

def word : List (Move V) → Word
  | [] => []
  | .jump _ _ _ :: ms => word ms
  | .fill :: ms => .F :: word ms
  | .send _ :: ms => .S :: word ms
  | .emit :: ms => .E :: word ms
  | .receive _ :: ms => .R :: word ms

variable [DecidableEq V]

/-- Check all the local incidences, the occupations just before each move
and the exact final board. The input graph need not be a tree. -/
def check (H : SimpleGraph V) [DecidableRel H.Adj] (x : V) (Q : Finset V) :
    Finset V → List (Move V) → Bool
  | P, [] => decide (P = Q)
  | P, .jump a b c :: ms =>
      decide (H.Adj a b ∧ H.Adj b c ∧ a ∈ P ∧ b ∈ P ∧ c ∉ P) &&
        check H x Q (insert c ((P.erase a).erase b)) ms
  | P, .fill :: ms => decide (x ∉ P) && check H x Q (insert x P) ms
  | P, .send y :: ms => decide (H.Adj x y ∧ x ∈ P ∧ y ∉ P) &&
      check H x Q (insert y (P.erase x)) ms
  | P, .emit :: ms => decide (x ∈ P) && check H x Q (P.erase x) ms
  | P, .receive y :: ms => decide (H.Adj y x ∧ y ∈ P ∧ x ∈ P) &&
      check H x Q ((P.erase y).erase x) ms

variable [DecidableEq W]

/-- A request affects only the indicated exterior sites. -/
inductive Provide (G : SimpleGraph (V ⊕ W)) (x : V) : Letter → Finset W → Finset W → Prop
  | fill {S : Finset W} {p g : W} (xp : G.Adj (inl x) (inr p))
      (pg : G.Adj (inr p) (inr g)) (hp : p ∈ S) (hg : g ∈ S) :
      Provide G x .F S ((S.erase g).erase p)
  | send {S : Finset W} {p : W} (xp : G.Adj (inl x) (inr p)) (hp : p ∈ S) :
      Provide G x .S S (S.erase p)
  | emit {S : Finset W} {p g : W} (xp : G.Adj (inl x) (inr p))
      (pg : G.Adj (inr p) (inr g)) (hp : p ∈ S) (hg : g ∉ S) :
      Provide G x .E S (insert g (S.erase p))
  | receive {S : Finset W} {p : W} (xp : G.Adj (inl x) (inr p)) (hp : p ∉ S) :
      Provide G x .R S (insert p S)

/-- A legal external schedule. Occupations cannot be reset for free. -/
def Supply (G : SimpleGraph (V ⊕ W)) (x : V) (T : Finset W) :
    Finset W → Word → Prop
  | S, [] => ReflTransGen (Jump (G.comap inr)) S T
  | S, l :: w => ∃ U U', ReflTransGen (Jump (G.comap inr)) S U ∧
      Provide G x l U U' ∧ Supply G x T U' w

private lemma jump_iff {A : Type} [d : DecidableEq A] {G : SimpleGraph A} {P Q : Finset A} :
    Jump G P Q ↔ ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ a ∈ P ∧ b ∈ P ∧ c ∉ P ∧
      Q = insert c ((P.erase a).erase b) := by
  unfold Jump
  rw [show (fun a b : A => Classical.propDecidable (a = b)) = d from Subsingleton.elim _ _]

variable {G : SimpleGraph (V ⊕ W)} {H : SimpleGraph V} {x : V} {P Q : Finset V}
    {S T : Finset W}

/-- Lift a sequence of exterior jumps while keeping the local board fixed. -/
theorem exterior (P : Finset V) (h : ReflTransGen (Jump (G.comap inr)) S T) :
    ReflTransGen (Jump G) (P.disjSum S) (P.disjSum T) := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    obtain ⟨a,b,c,ab,bc,ha,hb,hc,rfl⟩ := jump_iff.mp h
    apply ih.tail
    refine jump_iff.mpr ⟨inr a, inr b, inr c, ab, bc, by simp [ha], by simp [hb],
      by simp [hc], ?_⟩
    ext v
    cases v <;> simp

/-- Every accepted transcript yields a play on any host containing the
local edges, given a provider for just its word. -/
theorem sound [DecidableRel H.Adj] {ms : List (Move V)}
    (edges : ∀ ⦃u v⦄, H.Adj u v → G.Adj (inl u) (inl v))
    (ok : check H x Q P ms = true) (supply : Supply G x T S (word ms)) :
    ReflTransGen (Jump G) (P.disjSum S) (Q.disjSum T) := by
  induction ms generalizing P S with
  | nil =>
    simp [check] at ok
    subst P
    exact exterior Q supply
  | cons m ms ih =>
    cases m <;> simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
    · obtain ⟨⟨ab,bc,ha,hb,hc⟩,ok⟩ := ok
      refine (ih ok supply).head (jump_iff.mpr ⟨_,_,_,edges ab,edges bc,by simp [ha],
        by simp [hb],by simp [hc],?_⟩)
      ext v
      cases v <;> simp
    all_goals
      rw [word, Supply] at supply
      obtain ⟨U,U',prep,req,rest⟩ := supply
      refine (exterior P prep).trans ((ih ok.2 rest).head ?_)
      cases req
    · rename_i p g xp pg hp hg
      refine jump_iff.mpr ⟨_,_,_,pg.symm,xp.symm,by simp [hg],by simp [hp],
        by simp [ok.1],?_⟩
      ext v
      cases v <;> simp
    · rename_i p xp hp
      refine jump_iff.mpr ⟨_,_,_,xp.symm,edges ok.1.1,by simp [hp],by simp [ok.1.2.1],
        by simp [ok.1.2.2],?_⟩
      ext v
      cases v <;> simp
    · rename_i p g xp pg hp hg
      refine jump_iff.mpr ⟨_,_,_,xp,pg,by simp [ok.1],by simp [hp],by simp [hg],?_⟩
      ext v
      cases v <;> simp
    · rename_i p xp hp
      refine jump_iff.mpr ⟨_,_,_,edges ok.1.1,xp,by simp [ok.1.2.1],by simp [ok.1.2.2],
        by simp [hp],?_⟩
      ext v
      cases v <;> simp

/-- Semantics of a word on a local board, independent of the transcript. -/
def Realizes (H : SimpleGraph V) (x : V) (P Q : Finset V) (w : Word) : Prop :=
  ∀ {W : Type} [DecidableEq W] {G : SimpleGraph (V ⊕ W)} {S T : Finset W},
    (∀ ⦃u v⦄, H.Adj u v → G.Adj (inl u) (inl v)) → Supply G x T S w →
    ReflTransGen (Jump G) (P.disjSum S) (Q.disjSum T)

theorem realizes [DecidableRel H.Adj] {ms : List (Move V)}
    (ok : check H x Q P ms = true) : Realizes H x P Q (word ms) := by
  intro W d G S T edges supply
  exact sound edges ok supply

/-- A pair of transcripts for the same target. -/
structure Cert (V : Type) where
  full : List (Move V)
  hole : Option V
  alt : List (Move V)

variable [Fintype V]

def start : Option V → Finset V
  | none => univ
  | some i => univ.erase i

def ready : Word → Bool
  | .F :: .S :: _ | .S :: .F :: _ | .F :: .F :: _ | .F :: .E :: _ => true
  | _ => false

theorem ready_iff {w : Word} : ready w = true ↔ TreeWords.Ready w := by
  constructor
  · intro h
    unfold ready at h
    split at h <;> first | constructor | contradiction
  · intro h
    cases h <;> rfl

/-- Numerical checks equivalent to the input of the induction in TreeWords. -/
def costs (n : ℕ) (z : Bool) (w t : Word) : Bool :=
  decide (pairs w ≤ Nat.fib n ∧ singles w ≤ Nat.fib (n - 1) ∧ outgoing w ≤ n ∧
    (n ≤ 1 → w = []) ∧
    (n ≤ 11 → 2 * pairs w ≤ 4 * n ∧ 2 * w.length ≤ 7 * n) ∧
    (n ≤ 7 → 5 * pairs w ≤ 3 * n ∧ 5 * w.length ≤ 5 * n) ∧
    outgoing t ≤ n ∧
    (n ≤ 11 → 5 * pairs t ≤ 3 * n ∧ 5 * t.length ≤ 5 * n) ∧
    (12 ≤ n → pairs t ≤ Nat.fib (n - 6) + z.toNat ∧
      singles t ≤ Nat.fib (n - 7) + (!z).toNat))

theorem costs_iff {n : ℕ} {z : Bool} {w t : Word} :
    costs n z w t = true ↔ Bounds n z w t := by
  rw [costs, decide_eq_true_eq]
  constructor
  · rintro ⟨p,b,o,u,m,s,o',l,r⟩
    refine ⟨⟨⟨p,b,o,u⟩,?_,?_⟩,?_,?_⟩
    · intro h
      obtain ⟨h₁,h₂⟩ := m (or_self_iff.mp h)
      exact ⟨h₁,h₂,o⟩
    · intro h
      obtain ⟨h₁,h₂⟩ := s (or_self_iff.mp h)
      exact ⟨h₁,h₂,o⟩
    · exact fun h => ⟨(l h).1, (l h).2, o'⟩
    · exact fun h => ⟨(r h).1, (r h).2, o'⟩
  · intro h
    have f := h.full.full
    refine ⟨f.pair, f.single, f.back, f.tiny, ?_, ?_, ?_, ?_, ?_⟩
    · intro k
      exact ⟨(h.full.medium (.inl k)).pair, (h.full.medium (.inl k)).length⟩
    · intro k
      exact ⟨(h.full.small (.inl k)).pair, (h.full.small (.inl k)).length⟩
    · by_cases k : n ≤ 11
      · exact (h.small k).back
      · exact (h.large (by omega)).back
    · exact fun k => ⟨(h.small k).pair, (h.small k).length⟩
    · exact fun k => ⟨(h.large k).pair, (h.large k).single⟩

def verify (H : SimpleGraph V) [DecidableRel H.Adj] (x : V) (Q : Finset V) (c : Cert V) :
    Bool :=
  check H x Q univ c.full && check H x Q (start c.hole) c.alt &&
    (c.hole.isNone || ready (word c.alt)) &&
    costs (Fintype.card V) (decide (x ∈ Q)) (word c.full) (word c.alt)

/-- One certificate supplies both choices in the tree induction. Coverage
of all desired instances and independence of the target are separate. -/
theorem verify_sound [DecidableRel H.Adj] {c : Cert V}
    (ok : verify H x Q c = true) :
    Bounds (Fintype.card V) (decide (x ∈ Q)) (word c.full) (word c.alt) ∧
    Realizes H x univ Q (word c.full) ∧
    Realizes H x (start c.hole) Q (word c.alt) ∧
    (c.hole = none ∨ TreeWords.Ready (word c.alt)) := by
  simp only [verify, Bool.and_eq_true, Bool.or_eq_true, Option.isNone_iff_eq_none,
    ready_iff, costs_iff] at ok
  exact ⟨ok.2, realizes ok.1.1.1, realizes ok.1.1.2, ok.1.2⟩

/-- The one hole belongs to exactly one side. The final target must be
independent in the entire host, including any extra edges. -/
theorem Realizes.finish [Fintype W] {w : Word} (r : Realizes H x P Q w)
    (edges : ∀ ⦃u v⦄, H.Adj u v → G.Adj (inl u) (inl v))
    (supply : Supply G x T S w)
    (one : (P = univ ∧ ∃ y, S = univ.erase y) ∨ (S = univ ∧ ∃ i, P = univ.erase i))
    (indep : G.IsIndepSet (Q.disjSum T : Set (V ⊕ W))) :
    Finish G (Q.disjSum T) := by
  have play := r edges supply
  have start_eq : ∃ v : V ⊕ W, P.disjSum S =
      @Finset.erase _ (fun a b => Classical.propDecidable (a = b)) univ v := by
    rcases one with ⟨rfl,y,rfl⟩ | ⟨rfl,i,rfl⟩
    · refine ⟨inr y, ?_⟩
      ext v
      cases v <;> simp
    · refine ⟨inl i, ?_⟩
      ext v
      cases v <;> simp
  obtain ⟨v,e⟩ := start_eq
  rw [e] at play
  refine ⟨⟨v,play⟩,?_⟩
  rintro ⟨_,a,b,_,ab,_,ha,hb,_⟩
  exact indep ha hb ab.ne ab

/-- On the eight-vertex path the alternative trace makes three internal
jumps before the requests S,F,E. -/
example : verify (SimpleGraph.pathGraph 8) 0 {1,3,5,7}
    ⟨[.emit, .jump 2 1 0, .send 1, .fill, .jump 4 3 2, .jump 1 2 3,
      .send 1, .fill, .jump 0 1 2, .fill, .send 1, .fill, .jump 6 5 4,
      .jump 3 4 5, .jump 1 2 3, .send 1],
     some 4, [.jump 6 5 4, .jump 3 4 5, .jump 1 2 3, .send 1, .fill, .emit]⟩ = true := by
  decide

example : check (SimpleGraph.pathGraph 5) 0 {0,2,4} univ
    [.receive 1, .fill, .jump 3 2 1, .jump 0 1 2, .fill] = true := by decide

end EdgeLoss.TreeReplay
