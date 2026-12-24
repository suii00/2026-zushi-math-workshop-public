import GPFTribonacci

/-!
Encode the directions of triples over the field of residues modulo p.
The three affine charts have p², p and 1 elements. A final code is
reserved for the zero vector. All computations use natural numbers.
-/

namespace GPFTribonacci.QuotientPeriod

private theorem inj_aux {a p : Nat} (hp : Prime p) (ha : ¬ p ∣ a)
    {i j : Nat} (hij : i ≤ j) (hj : j < p) (h : i * a % p = j * a % p) : i = j := by
  obtain ⟨u, v, he⟩ := Nat.mod_eq_mod_iff.mp h
  have div : p ∣ (j - i) * a := by
    rw [Nat.sub_mul]
    apply (Nat.dvd_add_left (Nat.dvd_mul_left p v)).mp
    have le := Nat.mul_le_mul_right a hij
    rw [show j * a - i * a + v * p = u * p by omega]
    exact Nat.dvd_mul_left _ _
  have eq := Nat.mod_eq_zero_of_dvd ((prime_dvd_mul hp div).resolve_right ha)
  rw [Nat.mod_eq_of_lt (by omega : j - i < p)] at eq
  omega

/-- Multiplication by a nonzero residue permutes the finite residue set. -/
private theorem has_unit {p a : Nat} (hp : Prime p) (ha : ¬ p ∣ a) :
    ∃ i, i ∈ List.range p ∧ i * a % p = 1 := by
  have big := hp.1
  let ys := (List.range p).map (fun i => i * a % p)
  have distinct : ys.Nodup := by
    refine List.nodup_iff_eq_of_getElem_eq.mpr ?_
    intro i j hi hj e
    simp only [ys, List.length_map, List.length_range] at hi hj
    simp only [ys, List.getElem_map, List.getElem_range] at e
    rcases Nat.le_total i j with le | ge
    · exact inj_aux hp ha le hj e
    · exact (inj_aux hp ha ge hi e.symm).symm
  change ∃ i, i ∈ List.range p ∧ (fun j => j * a % p) i = 1
  suffices h : 1 ∈ ys from List.mem_map.mp h
  apply Classical.byContradiction
  intro missing
  have bigger : (1 :: ys).Nodup := List.nodup_cons.mpr ⟨missing, distinct⟩
  have covered : 1 :: ys ⊆ List.range p := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · exact List.mem_range.mpr big
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
    exact List.mem_range.mpr (Nat.mod_lt _ (by omega))
  have impossible := bigger.length_le_of_subset covered
  simp [ys] at impossible
  omega

private def inv (p a : Nat) : Nat :=
  ((List.range p).find? (fun i => i * a % p == 1)).getD 0

private theorem inv_mul {p a : Nat} (hp : Prime p) (ha : ¬ p ∣ a) :
    inv p a * a % p = 1 := by
  unfold inv
  cases h : (List.range p).find? (fun i => i * a % p == 1) with
  | none =>
    obtain ⟨i, hi, he⟩ := has_unit hp ha
    exact False.elim (List.find?_eq_none.mp h i hi (beq_iff_eq.mpr he))
  | some i =>
    have he := List.find?_some h
    exact beq_iff_eq.mp he

private def pivot (p : Nat) (x : State) : Nat :=
  if x.a % p ≠ 0 then x.a else if x.b % p ≠ 0 then x.b
  else if x.c % p ≠ 0 then x.c else 1

private theorem pivot_unit {p : Nat} (hp : Prime p) (x : State) : ¬ p ∣ pivot p x := by
  unfold pivot
  split
  · rename_i ne
    exact fun h => ne (Nat.mod_eq_zero_of_dvd h)
  split
  · rename_i ne
    exact fun h => ne (Nat.mod_eq_zero_of_dvd h)
  split
  · rename_i ne
    exact fun h => ne (Nat.mod_eq_zero_of_dvd h)
  · exact fun h => by have := Nat.eq_one_of_dvd_one h; have := hp.1; omega

private def normalize (p : Nat) (x : State) : State :=
  let k := inv p (pivot p x)
  ⟨x.a * k % p, x.b * k % p, x.c * k % p⟩

private def charts (p : Nat) (y : State) : Prop :=
  y.b < p ∧ y.c < p ∧
    (y.a = 1 ∨ (y.a = 0 ∧ y.b = 1) ∨ (y.a = 0 ∧ y.b = 0 ∧ y.c ≤ 1))

private theorem normal_chart {p : Nat} (hp : Prime p) (x : State) :
    charts p (normalize p x) := by
  have pos : 0 < p := Nat.lt_of_lt_of_le (by decide) hp.1
  have unit := inv_mul hp (pivot_unit hp x)
  rw [Nat.mul_comm] at unit
  let k := inv p (pivot p x)
  change pivot p x * k % p = 1 at unit
  have zero (z : Nat) (hz : z % p = 0) : z * k % p = 0 := by
    rw [Nat.mul_mod, hz, Nat.zero_mul, Nat.zero_mod]
  refine ⟨Nat.mod_lt _ pos, Nat.mod_lt _ pos, ?_⟩
  by_cases ha : x.a % p = 0
  · by_cases hb : x.b % p = 0
    · refine Or.inr (Or.inr ⟨zero _ ha, zero _ hb, ?_⟩)
      by_cases hc : x.c % p = 0
      · exact Nat.le_trans (Nat.le_of_eq (zero _ hc)) (by decide)
      · rw [show pivot p x = x.c by simp [pivot, ha, hb, hc]] at unit
        exact Nat.le_of_eq unit
    · rw [show pivot p x = x.b by simp [pivot, ha, hb]] at unit
      exact Or.inr (Or.inl ⟨zero _ ha, unit⟩)
  · rw [show pivot p x = x.a by simp [pivot, ha]] at unit
    exact Or.inl unit

private def pack (p : Nat) (y : State) : Nat :=
  if y.a = 1 then y.b + p * y.c
  else if y.b = 1 then p^2 + y.c
  else p^2 + p + y.c

/-- A projective direction or the separate code for the zero vector.
The final reduction makes the definition total even at composite moduli. -/
def code (p : Nat) (x : State) : Fin (p^2+p+2) :=
  ⟨pack p (normalize p x) % (p^2+p+2), Nat.mod_lt _ (by omega)⟩

private def unpack (p n : Nat) : State :=
  if n < p^2 then ⟨1, n % p, n / p⟩
  else if n < p^2 + p then ⟨0, 1, n - p^2⟩
  else ⟨0, 0, n - (p^2 + p)⟩

private theorem unpack_pack {p : Nat} {y : State} (h : charts p y) :
    unpack p (pack p y % (p^2+p+2)) = y := by
  obtain ⟨hb, hc, h1 | ⟨h0, h1⟩ | ⟨h0, h00, hsmall⟩⟩ := h
  · have bound : y.b + p * y.c < p ^ 2 := by
      have le := Nat.mul_le_mul_left p hc
      rw [Nat.mul_succ] at le
      rw [Nat.pow_two]
      omega
    have pos : 0 < p := by omega
    rw [pack, ite_eq_left h1, Nat.mod_eq_of_lt (by omega), unpack, ite_eq_left bound,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb, Nat.add_mul_div_left _ _ pos,
      Nat.div_eq_of_lt hb, Nat.zero_add, ← h1]
  · rw [pack, ite_eq_right (by omega), ite_eq_left h1, Nat.mod_eq_of_lt (by omega),
      unpack, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left, ← h0, ← h1]
  · rw [pack, ite_eq_right (by omega), ite_eq_right (by omega), Nat.mod_eq_of_lt (by omega),
      unpack, ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]
    exact (State.mk.injEq ..).mpr ⟨h0.symm, h00.symm, rfl⟩

theorem code_sound {p : Nat} (hp : Prime p) {x y : State} (h : code p x = code p y) :
    ∃ c : Nat, ¬ p ∣ c ∧ (x.a*c)%p = y.a%p ∧ (x.b*c)%p = y.b%p ∧ (x.c*c)%p = y.c%p := by
  have he : normalize p x = normalize p y := by
    have e := congrArg (fun r => unpack p r.val) h
    exact (unpack_pack (normal_chart hp x)).symm.trans (e.trans (unpack_pack (normal_chart hp y)))
  let u := inv p (pivot p x)
  let v := inv p (pivot p y)
  have uv : v * pivot p y % p = 1 := inv_mul hp (pivot_unit hp y)
  have unit : ¬ p ∣ u := by
    intro du
    have hu : u * pivot p x % p = 1 := inv_mul hp (pivot_unit hp x)
    rw [Nat.mul_mod, Nat.mod_eq_zero_of_dvd du, Nat.zero_mul, Nat.zero_mod] at hu
    contradiction
  have scale (a b : Nat) (e : a * u % p = b * v % p) :
      a * (u * pivot p y) % p = b % p := by
    rw [← Nat.mul_assoc, ← Nat.mod_mul_mod, e, Nat.mod_mul_mod, Nat.mul_assoc,
      ← Nat.mul_mod_mod, uv, Nat.mul_one]
  obtain ⟨ha, hb, hc⟩ := State.mk.inj he
  exact ⟨u * pivot p y, fun hd => pivot_unit hp y ((prime_dvd_mul hp hd).resolve_left unit),
    scale _ _ ha, scale _ _ hb, scale _ _ hc⟩

#print axioms code_sound

end GPFTribonacci.QuotientPeriod
