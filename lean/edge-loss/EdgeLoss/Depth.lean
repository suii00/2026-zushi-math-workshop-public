module

public import EdgeLoss.Game
public import EdgeLoss.Scale

@[expose] public section

/-!
# 問題 13 の派生問題における低次数点と深さ

次数は削除前に、中心への距離は削除後に測る。中心は低次数点の補集合。
空の中心での下限は 0 になるため、距離の性質を使う際は中心の非空性を示す。
-/

namespace EdgeLoss

open SimpleGraph Finset
open scoped Classical

/-- 削除前のグラフで次数が閾値を超えない頂点。 -/
noncomputable def low {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Fin n) :=
  univ.filter fun x => (G.neighborSet x).ncard ≤ n / 100

/-- 外側を `T` としたときの、グラフ `H` 内での中心への最短距離。 -/
noncomputable def depth {n : ℕ} (H : SimpleGraph (Fin n)) (T : Finset (Fin n))
    (v : Fin n) : ℕ :=
  sInf {d : ℕ | ∃ y, y ∉ T ∧ H.dist v y = d}

end EdgeLoss
