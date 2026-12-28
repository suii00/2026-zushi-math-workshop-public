import LeanPractice
import Mathlib.Data.Fintype.Powerset

/-! 問題13。外部の公開証明を、駒表示の F と根の操作費に移す。
    Lean の版が異なるので、この二つの定義群だけを本リポジトリから抜き出した。
    対象ファイルの確認方法と外部証明への参照は Paired.md を参照。 -/

noncomputable section
namespace EdgeLoss
open SimpleGraph Finset
open scoped Classical

variable {V : Type} [Fintype V]

/-- A legal jump, with the landing vertex recorded last. -/
def Jump (G : SimpleGraph V) (p q : Finset V) : Prop :=
  ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ a ∈ p ∧ b ∈ p ∧ c ∉ p ∧
    q = insert c ((p.erase a).erase b)

/-- Start with exactly one hole, allow zero jumps, and finish only when
no further jump is possible. -/
def Finish (G : SimpleGraph V) (p : Finset V) : Prop :=
  (∃ x : V, Relation.ReflTransGen (Jump G) (univ.erase x) p) ∧
  ¬ ∃ q, Jump G p q

def F (G : SimpleGraph V) : ℕ :=
  (univ.filter (Finish G)).sup Finset.card

theorem le_F {G : SimpleGraph V} {p : Finset V} (h : Finish G p) : p.card ≤ F G :=
  le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_univ _, h⟩)

end EdgeLoss

namespace EdgeLoss.StrictThird

open SimpleGraph Finset

open scoped Classical

variable {V : Type} {G : SimpleGraph V} {x e : V}
    {A p q r : Finset V}

/-- A segment of a four-operation play. Only a fill at x is free.
The finite board A is a subset of the ambient graph's vertices. -/
inductive Play (G : SimpleGraph V) (A : Finset V) (x : V) :
    Finset V → Finset V → ℕ → Prop
  | nil (p : Finset V) : Play G A x p p 0
  | jump {p q : Finset V} (h : Jump G p q) (dest : q ⊆ A) : Play G A x p q 1
  | fill {p : Finset V} (h : x ∉ p) (hx : x ∈ A) : Play G A x p (insert x p) 0
  | clear {p : Finset V} (h : x ∈ p) : Play G A x p (p.erase x) 1
  | pair {p : Finset V} {y : V} (a : G.Adj x y) (h : x ∈ p) (hy : y ∈ p) :
      Play G A x p ((p.erase x).erase y) 1
  | slide {p : Finset V} {y : V} (a : G.Adj x y) (h : x ∈ p) (hy : y ∉ p) (dest : y ∈ A) :
      Play G A x p (insert y (p.erase x)) 1
  | append {p q r : Finset V} {i j : ℕ} (a : Play G A x p q i) (b : Play G A x q r j) :
      Play G A x p r (i+j)

def Stable (G : SimpleGraph V) (p : Finset V) := ∀ a ∈ p, ∀ b ∈ p, ¬ G.Adj a b

def Minimal (G : SimpleGraph V) (A : Finset V) (x : V) (m : ℕ) :=
  ∀ q k, Play G A x A q k → Stable G q → m ≤ k

end EdgeLoss.StrictThird

namespace Transfer29
open FoolsSolitaire Finset EdgeLoss.StrictThird
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S H K : Finset V} {x y : V}

theorem jump_of_step (s : Step G S H K) : EdgeLoss.Jump G (pegs S H) (pegs S K) := by
  obtain ⟨a,b,c,⟨_,ha,hb,hc,_,ac,bc,e,g,oa,ob,ic⟩,rfl⟩ := s
  refine ⟨a,b,c,e,g,mem_sdiff.mpr ⟨ha,oa⟩,mem_sdiff.mpr ⟨hb,ob⟩,
    fun h => (mem_sdiff.mp h).2 ic, ?_⟩
  ext v
  by_cases eq : v = c
  · subst v
    simp [pegs, jump, hc, ac.symm, bc.symm]
  · simp only [pegs, jump, mem_sdiff, mem_erase, mem_insert]
    tauto

theorem project (play : Reach G S H K) (x : V) :
    ∃ j, Play G S x (pegs S H) (pegs S K) j ∧
      j + (pegs S K).card = (pegs S H).card ∧ K.card = H.card + j := by
  induction play with
  | refl => exact ⟨0,.nil _,by simp,by simp⟩
  | tail _ step ih =>
    obtain ⟨j,p,h,t⟩ := ih
    have := step.card_pegs
    have := step.card_holes
    exact ⟨j+1,.append p (.jump (jump_of_step step) sdiff_subset),by omega,by omega⟩

theorem cost {m : ℕ} (lb : Minimal G S x m) (conn : Connected G S)
    (wf : WellFormed S H) (pos : 0 < H.card) (first : Play G S x S (pegs S H) 1) :
    m + f G S H + H.card ≤ S.card + 1 := by
  obtain ⟨K,⟨reach,stop⟩,count⟩ := f_attained G wf
  obtain ⟨j,p,c,h⟩ := project reach x
  have b := lb _ _ (.append first p) (stop.independent conn (card_pos.mp (by omega))).2
  have h1 : (pegs S H).card = S.card - H.card := card_sdiff_of_subset wf
  have h2 := card_le_card (show H ⊆ S from wf)
  omega

theorem two_openings {m : ℕ} (lb : Minimal G S x m) (conn : Connected G S)
    (hx : x ∈ S) (hy : y ∈ S) (edge : G.Adj x y) :
    m + f G S {x} ≤ S.card ∧ m + f G S {x,y} + 1 ≤ S.card := by
  have c := cost lb conn (H := {x}) (singleton_subset_iff.mpr hx) (by simp)
    (by rw [pegs, sdiff_singleton_eq_erase]; exact .clear hx)
  have b := cost lb conn (H := {x,y})
    (insert_subset hx (singleton_subset_iff.mpr hy)) (by simp [edge.ne])
    (by
      have eq : pegs S {x,y} = (S.erase x).erase y := by
        ext v
        simp only [pegs, mem_sdiff, mem_insert, mem_singleton, mem_erase]
        tauto
      rw [eq]
      exact .pair edge hx hy)
  simp only [card_singleton, card_insert_of_notMem (show x ∉ ({y} : Finset V) by
    simp [edge.ne])] at c b
  omega

theorem rooted {m : ℕ} (lb : Minimal G S x m) (conn : Connected G S)
    (size : 2 ≤ S.card) (hx : x ∈ S) :
    2*m + alpha G S + 1 ≤ 2*S.card := by
  have proper : ({x} : Finset V) ≠ S := by
    rintro rfl
    simp at size
  obtain ⟨v,hv,y,hy,ne,e⟩ :=
    conn.2 {x} (singleton_subset_iff.mpr hx) (singleton_nonempty x) proper
  have eq : v = x := mem_singleton.mp hv
  subst v
  obtain ⟨one,two⟩ := two_openings lb conn hx hy e
  have pair := paired_scores S conn size x hx y hy e.ne
  omega

theorem other_opening {m : ℕ} (lb : Minimal G S x m) (conn : Connected G S)
    (hx : x ∈ S) (hy : y ∈ S) (edge : G.Adj x y) :
    m + f G S {y} ≤ S.card := by
  have c := cost lb conn (H := {y}) (singleton_subset_iff.mpr hy) (by simp) (by
    have eq : pegs S {y} = insert x ((S.erase x).erase y) := by
      ext v
      by_cases vx : v = x
      · simp [pegs,vx,hx,edge.ne]
      · simp [pegs,vx,and_comm]
    rw [eq]
    exact .append (.pair edge hx hy) (.fill (by simp) hx))
  simp only [card_singleton] at c
  omega

theorem rigidity {m : ℕ} (lb : Minimal G S x m) (conn : Connected G S)
    (size : 2 ≤ S.card) (hx : x ∈ S) (hy : y ∈ S) (edge : G.Adj x y)
    (eq : 2*m + alpha G S + 1 = 2*S.card) :
    f G S {x} = f G S {x,y} + 1 ∧ f G S {x} = f G S {y} ∧
      f G S {x} + f G S {x,y} = alpha G S := by
  obtain ⟨one,two⟩ := two_openings lb conn hx hy edge
  have z := other_opening lb conn hx hy edge
  have px := paired_scores S conn size x hx y hy edge.ne
  have py := paired_scores S conn size y hy x hx edge.ne'
  rw [show ({y,x} : Finset V) = {x,y} by ext v; simp [or_comm]] at py
  omega

theorem charge {m : ℕ} (lb : Minimal G S x m) (conn : Connected G S)
    (size : 2 ≤ S.card) (hx : x ∈ S) (a d : ℤ)
    (diff : d = (m : ℤ) + alpha G S - S.card)
    (matchBound : 2*d ≤ a + S.card - alpha G S)
    (sides : 1806*d+a+397 ≤ 1204*((S.card : ℤ)-alpha G S)) :
    4218*d+1602 ≤ 1205*(S.card : ℤ) := by
  have := rooted lb conn size hx
  omega

theorem free [Fintype V] (size : 2 ≤ Fintype.card V) (I : Finset V)
    (hi : Stable G I) : I.card ≤ 2 * EdgeLoss.F G := by
  obtain ⟨x,_,K,reach,stop,bound⟩ := solitaire_witness (G := G) univ size
  have term : EdgeLoss.Finish G (pegs univ K) := by
    constructor
    · refine ⟨x,?_⟩
      rw [← sdiff_singleton_eq_erase]
      change Relation.ReflTransGen (EdgeLoss.Jump G) (pegs univ {x}) (pegs univ K)
      clear bound stop
      induction reach with
      | refl => exact .refl
      | tail _ s ih => exact ih.tail (jump_of_step s)
    · rintro ⟨_,a,b,c,e,g,ha,hb,hc,_⟩
      exact stop.2 a b c ⟨stop.1,mem_univ _,mem_univ _,mem_univ _,e.ne,
        fun eq => hc (eq ▸ ha),g.ne,e,g,(mem_sdiff.mp ha).2,(mem_sdiff.mp hb).2,
        Classical.byContradiction (fun h => hc (mem_sdiff.mpr ⟨mem_univ _,h⟩))⟩
  exact le_trans (bound I ⟨subset_univ _,hi⟩) (Nat.mul_le_mul_left _ (EdgeLoss.le_F term))

/-- 公開版の同時帰納の五項を同じ仮定で全て取り出す。 -/
theorem bundle (conn : Connected G S) (size : 2 ≤ S.card) : Bundle G S :=
  bundle_of_producers (all_producers G) conn size

end Transfer29

#print axioms Transfer29.rooted
#print axioms Transfer29.rigidity
#print axioms Transfer29.charge
#print axioms Transfer29.free
#print axioms Transfer29.bundle
