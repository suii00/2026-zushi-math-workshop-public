module

public import EdgeLoss.StrictThird

@[expose] public section

/-! Two arm prices as an actual lower bound on plays at a fixed exterior vertex.
The local cost certificate may be the sum of shortest path distances,
one per arm. See PriceTransfer.md and ExteriorPrice.md for its construction
and the choices of exterior weights, including when the root is the hub. -/

namespace EdgeLoss.PriceTransfer

open SimpleGraph Finset StrictThird
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {r x : V}
    {p q S : Finset V} {k : ℕ}

/-- A is the union of the arms. Exterior steps go through the hub x.
    The paid root r lies outside the arms and can be the hub itself. -/
structure Certificate (G : SimpleGraph V) (x r : V) where
  A : Set V
  η : ℚ
  θ : ℚ
  h : V → ℚ
  cost : Finset V → ℚ
  θnonneg : 0 ≤ θ
  hub : x ∉ A
  root : r ∉ A
  atHub : r = x → 1 ≤ η + θ ∧ η - θ ≤ 1
  gate : ∀ {a b}, G.Adj a b → a ∈ A → b ∉ A → b = x
  hubVal : h x = 1 - 2*θ
  firstVal : ∀ {y}, G.Adj x y → y ∉ A → 1 - η - θ ≤ h y ∧ h y ≤ 1 - η + θ
  internal : ∀ {a}, a ∈ A → h a = 0
  exterior : ∀ {a b c}, G.Adj a b → G.Adj b c → a ≠ c →
    a ∉ A → b ∉ A → c ∉ A → h a + h b ≤ 1 + h c
  rootVal : 0 ≤ h r ∧ h r ≤ 1
  lastVal : ∀ {a}, G.Adj r a → a ∉ A → h r + h a ≤ 1 ∧ h r - h a ≤ 1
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
      · rw [d.add_out ic hc']
        linarith [(d.firstVal bc ic).1]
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
        rw [d.hubVal, d.internal ic]
        linarith [d.birth bc.symm ic hc', d.ignore ib (p.erase a), d.ignore ia p,
          (d.firstVal ab.symm ia).2]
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

theorem bound (play : Play G S r p q k) :
    d.potential q ≤ d.potential p + k := by
  induction play with
  | nil => simp
  | jump j => simpa using d.jump j
  | fill hp =>
    simp only [potential, d.add_out d.root hp, sum_insert hp, Nat.cast_zero]
    linarith [d.rootVal.1]
  | clear hp =>
    unfold potential
    rw [d.ignore d.root, Nat.cast_one]
    linarith [d.rootVal.2, sum_erase_add _ d.h hp]
  | @pair p y a hp hy =>
    have hy' := mem_erase.mpr ⟨a.ne',hy⟩
    unfold potential
    rw [Nat.cast_one]
    by_cases iy : y ∈ d.A
    · have rx := d.gate a.symm iy d.root
      have ax := a.symm
      rw [rx] at ax
      have hd := d.death ax iy hy'
      rw [d.ignore d.root] at hd
      linarith [sum_erase_add _ d.h hp, sum_erase_add _ d.h hy',
        d.internal iy, (d.atHub rx).1, congrArg d.h rx, d.hubVal]
    · rw [d.ignore iy, d.ignore d.root]
      linarith [sum_erase_add _ d.h hp, sum_erase_add _ d.h hy', (d.lastVal a iy).1]
  | @slide p y a hp hy =>
    have hy' : y ∉ p.erase r := fun h => hy (mem_of_mem_erase h)
    unfold potential
    rw [sum_insert hy', Nat.cast_one]
    by_cases iy : y ∈ d.A
    · have rx := d.gate a.symm iy d.root
      have ax := a.symm
      rw [rx] at ax
      have hd := d.birth ax iy hy'
      rw [d.ignore d.root] at hd
      linarith [sum_erase_add _ d.h hp, d.internal iy, (d.atHub rx).2,
        congrArg d.h rx, d.hubVal]
    · rw [d.add_out iy hy', d.ignore d.root]
      linarith [sum_erase_add _ d.h hp, (d.lastVal a iy).2]
  | append _ _ u v => push_cast; linarith

end Certificate
end EdgeLoss.PriceTransfer
