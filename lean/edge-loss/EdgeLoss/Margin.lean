module
public import EdgeLoss.StrictThird

@[expose] public section

/-! Project a rooted play to any family of disjoint components joined
to the same centre by a single edge each. See NeighbourLoss.md and the estimates for the excess. -/

namespace EdgeLoss.Margin

open SimpleGraph Finset StrictThird
open scoped Classical

variable {V ι : Type} {G : SimpleGraph V} {z x : V} {S A p q : Finset V}

structure Port (G : SimpleGraph V) (z : V) (S : Finset V) (x : V) : Prop where
  out : z ∉ S
  root : x ∈ S
  only : ∀ a ∈ S, ∀ b ∉ S, G.Adj a b → a = x ∧ b = z

/-- Charge the middle vertex unless it is the centre, in which
case charge the first vertex. Landing from another component is free. -/
theorem project_jump (z : V) (step : Jump G p q) :
    ∃ v, ∀ {S x}, Port G z S x →
      Play G S x (p ∩ S) (q ∩ S) (if v ∈ S then 1 else 0) := by
  obtain ⟨a,b,c,ab,bc,ha,hb,hc,rfl⟩ := step
  have ac : a ≠ c := fun h => hc (h ▸ ha)
  refine ⟨if b = z then a else b, ?_⟩
  intro S x port
  have hz := port.out
  by_cases bs : b ∈ S
  · have bz : b ≠ z := by grind
    rw [ite_eq_right bz, ite_eq_left bs]
    by_cases h : a ∈ S
    · by_cases j : c ∈ S
      · apply Play.jump _ inter_subset_right
        exact ⟨a,b,c,ab,bc,by simp [ha,h],by simp [hb,bs],by simp [hc],by
          ext u
          simp only [mem_inter,mem_insert,mem_erase]
          grind⟩
      · obtain ⟨rfl,rfl⟩ := port.only b bs c j bc
        convert Play.pair (A := S) (p := p ∩ S) ab.symm (by simp [hb,bs])
          (by simp [ha,h]) using 1
        ext u
        simp only [mem_inter,mem_insert,mem_erase]
        grind
    · obtain ⟨rfl,rfl⟩ := port.only b bs a h ab.symm
      have j : c ∈ S := by
        by_contra hn
        exact ac (port.only b bs c hn bc).2.symm
      convert Play.slide (A := S) (p := p ∩ S) bc (by simp [hb,bs])
        (by simp [hc]) j using 1
      ext u
      simp only [mem_inter,mem_insert,mem_erase]
      grind
  by_cases h : a ∈ S
  · obtain ⟨rfl,rfl⟩ := port.only a h b bs ab
    have j : c ∉ S := fun hn => ac (port.only c hn b bs bc.symm).1.symm
    rw [ite_eq_left rfl, ite_eq_left h]
    convert Play.clear (G := G) (A := S) (x := a) (p := p ∩ S)
      (by simp [ha,h]) using 1
    ext u
    simp only [mem_inter,mem_insert,mem_erase]
    grind
  have miss : (if b = z then a else b) ∉ S := by split <;> assumption
  rw [ite_eq_right miss]
  by_cases j : c ∈ S
  · obtain ⟨rfl,rfl⟩ := port.only c j b bs bc.symm
    convert Play.fill (G := G) (p := p ∩ S) (by simp [hc]) j using 1
    ext u
    simp only [mem_inter,mem_insert,mem_erase]
    grind
  convert Play.nil (G := G) (A := S) (x := x) (p ∩ S) using 1
  ext u
  simp only [mem_inter,mem_insert,mem_erase]
  grind

variable [Fintype ι] {parts : ι → Finset V} {root : ι → V} {n : ℕ}

private theorem single (dis : ∀ i j, i ≠ j → Disjoint (parts i) (parts j)) (v : V) :
    (∑ i, if v ∈ parts i then 1 else 0 : ℕ) ≤ 1 := by
  by_cases h : ∃ i, v ∈ parts i
  · obtain ⟨i,hi⟩ := h
    rw [sum_eq_single_of_mem i (mem_univ _) (by
      intro j _ ne
      exact ite_eq_right fun hj => disjoint_left.mp (dis j i ne) hj hi)]
    simp [hi]
  push Not at h
  simp [h]

theorem project (ports : ∀ i, Port G z (parts i) (root i))
    (dis : ∀ i j, i ≠ j → Disjoint (parts i) (parts j))
    (path : Play G A z p q n) :
    ∃ f : ι → ℕ, (∑ i, f i) ≤ n ∧
      ∀ i, Play G (parts i) (root i) (p ∩ parts i) (q ∩ parts i) (f i) := by
  induction path with
  | nil => exact ⟨fun _ => 0,by simp,fun _ => .nil _⟩
  | jump h _ =>
    obtain ⟨v,hv⟩ := project_jump z h
    exact ⟨_,single dis v,fun i => hv (ports i)⟩
  | @fill p h _ =>
    refine ⟨fun _ => 0,by simp,fun i => ?_⟩
    rw [insert_inter_of_notMem (ports i).out]
    exact .nil _
  | @clear p h =>
    refine ⟨fun _ => 0,by simp,fun i => ?_⟩
    convert Play.nil (G := G) (A := parts i) (x := root i) (p ∩ parts i) using 1
    have := (ports i).out
    ext u
    simp only [mem_inter,mem_erase]
    grind
  | @pair p y e h hy =>
    refine ⟨_,single dis y,fun i => ?_⟩
    have hz := (ports i).out
    by_cases hs : y ∈ parts i
    · rw [ite_eq_left hs,← ((ports i).only y hs z hz e.symm).1]
      convert Play.clear (G := G) (A := parts i) (x := y) (p := p ∩ parts i)
        (by simp [hy,hs]) using 1
      ext u
      simp only [mem_inter,mem_erase]
      grind
    rw [ite_eq_right hs]
    convert Play.nil (G := G) (A := parts i) (x := root i) (p ∩ parts i) using 1
    ext u
    simp only [mem_inter,mem_erase]
    grind
  | @slide p y e h hy _ =>
    refine ⟨fun _ => 0,by simp,fun i => ?_⟩
    have hz := (ports i).out
    by_cases hs : y ∈ parts i
    · rw [← ((ports i).only y hs z hz e.symm).1]
      convert Play.fill (G := G) (p := p ∩ parts i) (by simp [hy]) hs using 1
      ext u
      simp only [mem_inter,mem_erase,mem_insert]
      grind
    convert Play.nil (G := G) (A := parts i) (x := root i) (p ∩ parts i) using 1
    ext u
    simp only [mem_inter,mem_erase,mem_insert]
    grind
  | append _ _ ih jh =>
    obtain ⟨f,hf,fh⟩ := ih
    obtain ⟨g,hg,gh⟩ := jh
    exact ⟨fun i => f i + g i, by rw [sum_add_distrib]; exact Nat.add_le_add hf hg,
      fun i => (fh i).append (gh i)⟩

theorem copies {m : ℕ} (ports : ∀ i, Port G z (parts i) (root i))
    (dis : ∀ i j, i ≠ j → Disjoint (parts i) (parts j))
    (sub : ∀ i, parts i ⊆ p)
    (minimal : ∀ i, Minimal G (parts i) (root i) m)
    (path : Play G A z p q n) (finish : Stable G q) : Fintype.card ι * m ≤ n := by
  obtain ⟨f,hf,h⟩ := project ports dis path
  have sm : (∑ _i : ι, m) ≤ ∑ i, f i := by
    apply sum_le_sum
    intro i _
    have localPlay := h i
    rw [inter_eq_right.mpr (sub i)] at localPlay
    exact minimal i _ _ localPlay fun a ha b hb =>
      finish a (mem_inter.mp ha).1 b (mem_inter.mp hb).1
  simpa using sm.trans hf

/-- Ordinary play with any starting position. Only the components
which are full at the start are included in the family. -/
theorem jumps [Fintype V] {m : ℕ} (ports : ∀ i, Port G z (parts i) (root i))
    (dis : ∀ i j, i ≠ j → Disjoint (parts i) (parts j))
    (sub : ∀ i, parts i ⊆ p)
    (minimal : ∀ i, Minimal G (parts i) (root i) m)
    (path : Relation.ReflTransGen (Jump G) p q) (finish : Stable G q) :
    Fintype.card ι * m + q.card ≤ p.card := by
  suffices ∃ k, Play G univ z p q k ∧ k + q.card = p.card by
    obtain ⟨k,hk,e⟩ := this
    have := copies ports dis sub minimal hk finish
    omega
  clear finish
  induction path with
  | refl => exact ⟨0,.nil _,by simp⟩
  | @tail a b _ step ih =>
    obtain ⟨k,hk,e⟩ := ih
    refine ⟨k+1,hk.append (.jump step (subset_univ _)),?_⟩
    obtain ⟨v,w,u,vw,_,hv,hw,hu,rfl⟩ := step
    have := card_erase_add_one hv
    have := card_erase_add_one (show w ∈ a.erase v by simp [vw.ne',hw])
    rw [card_insert_of_notMem (by simp [hu])]
    omega

/-- A fixed error in the estimate on the joined graph can be
removed by using sufficiently many copies. The hypotheses on d', m',
and τ' concern the excess, ordinary pairs and cover of that graph. -/
theorem amplify {C d m τ : ℤ} (hc : 0 ≤ C)
    (many : ∀ p : ℤ, 0 < p → ∃ d' m' τ' : ℤ,
      p*d-1 ≤ d' ∧ p*m-1 ≤ m' ∧ τ' ≤ p*τ+1 ∧ 6*C*d'+m' ≤ 4*C*τ'+12) :
    6*C*d+m ≤ 4*C*τ := by
  let p := 10*C+14
  have hp : 0 < p := by dsimp [p]; omega
  obtain ⟨D,M,T,hd,hm,ht,h⟩ := many p hp
  have small : p*(6*C*d+m-4*C*τ) ≤ 10*C+13 := by
    linarith [mul_le_mul_of_nonneg_left hd hc,mul_le_mul_of_nonneg_left ht hc]
  by_contra! bad
  have gap : 1 ≤ 6*C*d+m-4*C*τ := by omega
  have := mul_le_mul_of_nonneg_left gap hp.le
  dsimp [p] at this small
  omega

theorem ratio {C d n m τ t : ℤ} (hc : 0 ≤ C)
    (margin : 6*C*d+m ≤ 4*C*τ) (matching : 2*d ≤ m+τ)
    (third : 3*d+1+t ≤ 2*(n-τ)) :
    (3*(8*C+2)+1)*d+(4*C+1)*(1+t) ≤ (8*C+2)*n := by
  linarith [mul_le_mul_of_nonneg_left third hc]

theorem finite {D τ α b : ℤ} (score : 6*D+2+b ≤ 4*τ)
    (size : 3*α+b ≥ 4*τ-4) : 2*D ≤ α := by omega

/-- With a nontrivial component after deleting the root, clear that
component by a pair removal and keep every isolated vertex occupied.
The cost estimate uses StrictThird.component on each nontrivial part.
For an isolated part the inputs satisfy s = a = f = 1. -/
theorem components {k n α t : ℕ} (s a f : ι → ℕ)
    (size : n = 1+∑ i, s i) (ind : α = t+∑ i, a i)
    (third : ∀ i, a i ≤ 3*f i) (fits : ∀ i, f i ≤ s i)
    (cost : k ≤ ∑ i, (s i-f i)) :
    3*(k+α)+3 ≤ 3*n+2*α+t := by
  have h := sum_le_sum (s := univ) (fun i _ => third i)
  rw [← mul_sum] at h
  have hsum : (∑ i, (s i-f i)) + (∑ i, f i) = ∑ i, s i := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun i _ => Nat.sub_add_cancel (fits i))
  omega

theorem spare {d n m τ : ℤ} (size : 2 ≤ n)
    (margin : 6*560*d+m ≤ 4*560*τ) (matching : 2*d ≤ m+τ)
    (third : 3*d+2 ≤ 2*(n-τ)) : 3*d+2 ≤ n := by
  by_cases pos : d ≤ 0
  · omega
  have h : 3*d < 2*τ := by
    by_contra! bad
    linarith
  omega

end EdgeLoss.Margin
