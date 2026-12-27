module

public import EdgeLoss.StrictThird

@[expose] public section

/-! Two arm prices as an actual lower bound on plays at the end of a path.
The local cost certificate may be the sum of shortest path distances,
one per arm. See PriceTransfer.md for its construction and the choice of
the exterior weights. -/

namespace EdgeLoss.PriceTransfer

open SimpleGraph Finset StrictThird
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {r x : V}
    {p q S : Finset V} {k : ℕ}

/-- A is the union of the arms. Exterior steps go through the hub x.
    The paid root r is not in an arm and has no neighbour in an arm. -/
structure Certificate (G : SimpleGraph V) (x r : V) where
  A : Set V
  η : ℚ
  θ : ℚ
  h : V → ℚ
  cost : Finset V → ℚ
  θnonneg : 0 ≤ θ
  hub : x ∉ A
  root : r ∉ A
  noRoot : ∀ {a}, G.Adj r a → a ∉ A
  gate : ∀ {a b}, G.Adj a b → a ∈ A → b ∉ A → b = x
  hubVal : h x = 1 - 2*θ
  firstVal : ∀ {y}, G.Adj x y → y ∉ A → h y = 1 - η - θ
  internal : ∀ {a}, a ∈ A → h a = 0
  exterior : ∀ {a b c}, G.Adj a b → G.Adj b c → a ≠ c →
    a ∉ A → b ∉ A → c ∉ A → h a + h b ≤ 1 + h c
  rootVal : h r = 0
  lastVal : ∀ {a}, G.Adj r a → h a = 0
  ignore : ∀ {a}, a ∉ A → ∀ P, cost (P.erase a) = cost P
  ordinary : ∀ {a b c P}, G.Adj a b → G.Adj b c →
    a ∈ A → b ∈ A → c ∈ A → a ∈ P → b ∈ P → c ∉ P →
    cost (insert c ((P.erase a).erase b)) ≤ cost P + 1
  birth : ∀ {a P}, G.Adj a x → a ∈ A → a ∉ P →
    cost (insert a P) ≤ cost P + (η+θ-1)
  death : ∀ {a P}, G.Adj a x → a ∈ A → a ∈ P →
    cost (P.erase a) ≤ cost P + (1-η+θ)
  two : ∀ {a b P}, G.Adj a b → G.Adj b x → a ∈ A → b ∈ A → a ∈ P → b ∈ P →
    cost ((P.erase a).erase b) ≤ cost P + (2-2*θ)
  slide : ∀ {b c P}, G.Adj x b → G.Adj b c → b ∈ A → c ∈ A → b ∈ P → c ∉ P →
    cost (insert c (P.erase b)) ≤ cost P + 2*θ

namespace Certificate

variable (d : Certificate G x r)

def potential (P : Finset V) : ℚ := d.cost P - ∑ v ∈ P, d.h v

private theorem add_out {a : V} (ha : a ∉ d.A) (hp : a ∉ p) :
    d.cost (insert a p) = d.cost p := by
  rw [← d.ignore ha (insert a p), erase_insert hp]

private theorem change {a b c : V} (ab : G.Adj a b) (bc : G.Adj b c)
    (ha : a ∈ p) (hb : b ∈ p) (hc : c ∉ p) :
    d.cost (insert c ((p.erase a).erase b)) + d.h a + d.h b ≤ d.cost p + 1 + d.h c := by
  have hc' : c ∉ (p.erase a).erase b := fun h =>
    hc (mem_of_mem_erase (mem_of_mem_erase h))
  have ac : a ≠ c := by rintro rfl; contradiction
  by_cases ia : a ∈ d.A
  · by_cases ib : b ∈ d.A
    · by_cases ic : c ∈ d.A
      · rw [d.internal ia, d.internal ib, d.internal ic]
        linarith [d.ordinary ab bc ia ib ic ha hb hc]
      · have := d.gate bc ib ic
        subst c
        rw [d.add_out ic hc', d.internal ia, d.internal ib, d.hubVal]
        linarith [d.two ab bc ia ib ha hb]
    · have := d.gate ab ia ib
      subst b
      rw [d.internal ia, d.hubVal]
      have he := d.ignore ib (p.erase a)
      have hd := d.death ab ia ha
      by_cases ic : c ∈ d.A
      · rw [d.internal ic]
        linarith [d.birth bc.symm ic hc']
      · rw [d.add_out ic hc', d.firstVal bc ic]
        linarith
  · by_cases ib : b ∈ d.A
    · have := d.gate ab.symm ib ia
      subst a
      by_cases ic : c ∈ d.A
      · rw [d.hubVal, d.internal ib, d.internal ic]
        have hb' : b ∈ p.erase x := mem_erase.mpr ⟨ab.ne',hb⟩
        have hc'' : c ∉ p.erase x := fun h => hc (mem_of_mem_erase h)
        linarith [d.slide ab bc ib ic hb' hc'', d.ignore ia p]
      · exact (ac (d.gate bc ib ic).symm).elim
    · by_cases ic : c ∈ d.A
      · have := d.gate bc.symm ic ib
        subst b
        rw [d.firstVal ab.symm ia, d.hubVal, d.internal ic]
        linarith [d.birth bc.symm ic hc', d.ignore ib (p.erase a), d.ignore ia p,
          d.θnonneg]
      · rw [d.add_out ic hc', d.ignore ib, d.ignore ia]
        linarith [d.exterior ab bc ac ia ib ic]

theorem jump (j : Jump G p q) :
    d.potential q ≤ d.potential p + 1 := by
  obtain ⟨a,b,c,ab,bc,ha,hb,hc,rfl⟩ := j
  have hb' : b ∈ p.erase a := mem_erase.mpr ⟨ab.ne',hb⟩
  have hc' : c ∉ (p.erase a).erase b := fun h =>
    hc (mem_of_mem_erase (mem_of_mem_erase h))
  unfold potential
  rw [sum_insert hc']
  linarith [d.change ab bc ha hb hc, sum_erase_add _ d.h ha,
    sum_erase_add _ d.h hb']

private theorem add_zero {a : V} (ha : a ∉ d.A) (hz : d.h a = 0) (hp : a ∉ p) :
    d.potential (insert a p) = d.potential p := by
  simp [potential, d.add_out ha hp, sum_insert hp, hz]

private theorem del_zero {a : V} (ha : a ∉ d.A) (hz : d.h a = 0) (hp : a ∈ p) :
    d.potential (p.erase a) = d.potential p := by
  rw [← d.add_zero ha hz (notMem_erase _ _), insert_erase hp]

theorem bound (play : Play G S r p q k) :
    d.potential q ≤ d.potential p + k := by
  induction play with
  | nil => simp
  | jump j => simpa using d.jump j
  | fill hp => simp [d.add_zero d.root d.rootVal hp]
  | clear hp => simp [d.del_zero d.root d.rootVal hp]
  | pair a hp hy =>
    have hy' := mem_erase.mpr ⟨a.ne',hy⟩
    rw [d.del_zero (d.noRoot a) (d.lastVal a) hy', d.del_zero d.root d.rootVal hp]
    simp
  | slide a hp hy =>
    have hy' := fun h => hy (mem_of_mem_erase (a := r) h)
    rw [d.add_zero (d.noRoot a) (d.lastVal a) hy', d.del_zero d.root d.rootVal hp]
    simp
  | append _ _ u v => push_cast; linarith

end Certificate
end EdgeLoss.PriceTransfer
