module

public import Std

@[expose] public section

/-!
# 問題13　サボテンの点数・閉路数と最大超過の算術

`CactusRank.md` の構成に必要な整数パラメータの存在と、
`CactusParity.md` の最大値公式の上下の一致を証明する。
ゲームの有限表の検査と、与えたパラメータでの盤の構成は仮定に残す。
-/

namespace EdgeLoss.CactusRank

/-- 二つの線形上界から得る上限。 -/
def cap (n a : Nat) : Nat := min (n / 5) ((6*n + 2*a - 1) / 31)

/-- 閉路数を高々 a にしたときの最大値の候補。 -/
def target (n a : Nat) : Nat :=
  if n % 10 = 0 ∧ a > n/10 ∧ (n < 50 ∨ a < n/10 + 3)
  then cap n a - 1 else cap n a

/-- 零、木と四角形の合成、四本の腕のいずれかで構成する。 -/
def witness (n a k : Nat) : Prop :=
  k = 0 ∨
  (∃ r s q t : Nat, r + s ≥ 1 ∧ s ≤ a ∧ q ≤ 4*r ∧ t ≤ 5 ∧ (r = 0 → t = 0) ∧
     n + 5 + 5*q = 31*r + 10*s + t ∧ k + 1 + q = 6*r + 2*s) ∨
  (∃ b : Nat, 5 ≤ b ∧ n = 10*b ∧ k = 2*b ∧ b + 3 ≤ a)

/-- 上界側で必要な線形制約。偶数点の第三式が偶奇を使った強化。 -/
def upper (n a d : Nat) : Prop :=
  5*d ≤ n ∧ 31*d + 1 ≤ 6*n + 2*a ∧
  (n % 2 = 0 → 51*d + 5 ≤ 10*n + 2*a) ∧
  (5*d = n → n % 10 = 5 ∨ 50 ≤ n)

theorem upper_le_target {n a d : Nat} (hn : n ≥ 1) (h : upper n a d) :
    d ≤ target n a := by
  unfold upper at h
  unfold target cap
  split <;> omega

/-- 合成で指定した q を、r 個の木に許される範囲で配れる。 -/
theorem distribute (r q : Nat) (hq : q ≤ 4*r) :
    ∃ js : List Nat, js.length = r ∧ js.sum = q ∧ ∀ j ∈ js, j ≤ 4 := by
  induction r generalizing q with
  | zero => exact ⟨[], by simp [show q = 0 by omega]⟩
  | succ r ih =>
    obtain ⟨js, hlen, hsum, hjs⟩ := ih (q - 4) (by omega)
    refine ⟨min q 4 :: js, by simp [hlen], ?_, ?_⟩
    · rw [List.sum_cons, hsum]
      omega
    · intro j hj
      rcases List.mem_cons.mp hj with h | h
      · omega
      · exact hjs _ h

/-- 五分の一に達する盤で必要な閉路数の下界。 -/
theorem equality_rank {d a : Nat} (h : upper (5*d) a d) :
    (d % 2 = 1 ∧ (d+1)/2 ≤ a) ∨ (d % 2 = 0 ∧ d ≥ 10 ∧ d/2 + 3 ≤ a) := by
  unfold upper at h
  omega

/-- 偶数点で新しい線形上界に達し得る点数。 -/
theorem parity_sharp_order {n a d : Nat} (h : upper n a d) (he : n % 2 = 0)
    (hs : 51*d + 5 = 10*n + 2*a) : n = 10*a + 26 ∧ d = 2*a + 5 := by
  unfold upper at h
  omega

private theorem mixed {n a k : Nat} (hk : k > 0) (hs : 5*k < n)
    (hr : 31*k + 1 ≤ 6*n + 2*a)
    (hcap : n ≤ 5*k + 5 ∨ 6*n + 2*a ≤ 31*k + 31) :
    witness n a k := by
  let s := min a ((k-1)/2)
  let r := (k - 2*s)/6 + 1
  refine Or.inr (Or.inl ⟨r, s, 6*r + 2*s - 1 - k, n - 5*k - r, ?_⟩)
  dsimp [r, s]
  omega

theorem target_witness (n a : Nat) (hn : n ≥ 1) : witness n a (target n a) := by
  let k := target n a
  change witness n a k
  by_cases hz : k = 0
  · exact Or.inl hz
  have h : 5*k ≤ n ∧ 31*k + 1 ≤ 6*n + 2*a ∧
      (n ≤ 5*k + 5 ∨ 6*n + 2*a ≤ 31*k + 31) ∧
      (5*k = n → k % 2 = 1 ∨ (10 ≤ k ∧ k/2 + 3 ≤ a)) := by
    dsimp [k, target, cap]
    split <;> omega
  by_cases he : 5*k = n
  · by_cases ho : k % 2 = 1
    · refine Or.inr (Or.inl ⟨0, (k+1)/2, 0, 0, ?_⟩)
      omega
    · refine Or.inr (Or.inr ⟨k/2, ?_⟩)
      omega
  · exact mixed (by omega) (by omega) h.2.1 h.2.2.1

/-- `attains d` は超過 d の盤があるという述語を想定する。 -/
theorem maximum {n a : Nat} (hn : n ≥ 1) (attains : Nat → Prop)
    (bound : ∀ d, attains d → upper n a d)
    (construct : ∀ k, witness n a k → ∃ d, attains d ∧ k ≤ d) :
    attains (target n a) ∧ ∀ d, attains d → d ≤ target n a := by
  have h := fun d hd => upper_le_target hn (bound d hd)
  obtain ⟨d, hd, hle⟩ := construct _ (target_witness n a hn)
  exact ⟨Nat.le_antisymm (h d hd) hle ▸ hd, h⟩

end EdgeLoss.CactusRank
