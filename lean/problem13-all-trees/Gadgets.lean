/-
Gadgets.lean: Local Fool's Solitaire move gadgets (G1–G9), helper combinators
for isolated-peg configurations, and the G1 even-list pairing lemma.
Zero sorry, zero native_decide, standard axioms only.
-/

import Graph
import TreeDecomp

namespace Problem13

open SimpleGraph

/-! ## Move Wrappers and Configuration Updates -/

theorem Reach.move {n : Nat} {G : SimpleGraph n} {S₀ S₁ : Fin n → Bool}
    (hreach : Reach G S₀ S₁) (x y z : Fin n)
    (hxy : G.adj x y) (hyz : G.adj y z)
    (hx : S₁ x = true) (hy : S₁ y = true) (hz : S₁ z = false) :
    Reach G S₀ (moveCfg S₁ x y z) :=
  Reach.tail hreach ⟨x, y, z, hxy, hyz, hx, hy, hz, rfl⟩

/-- Set all vertices in `hs` to `false` (holes), leaving other vertices as in `S`. -/
def clearHoles {n : Nat} (S : Fin n → Bool) (hs : List (Fin n)) : Fin n → Bool :=
  fun w => if w ∈ hs then false else S w

/-- Set vertex `x` to `true` (filled), leaving other vertices as in `S`. -/
def setTrue {n : Nat} (S : Fin n → Bool) (x : Fin n) : Fin n → Bool :=
  fun w => if w = x then true else S w

@[simp] theorem clearHoles_nil {n : Nat} (S : Fin n → Bool) :
    clearHoles S [] = S := by
  funext w
  simp [clearHoles]

@[simp] theorem clearHoles_mem {n : Nat} (S : Fin n → Bool) {hs : List (Fin n)} {w : Fin n}
    (hw : w ∈ hs) : clearHoles S hs w = false := by
  simp [clearHoles, hw]

@[simp] theorem clearHoles_not_mem {n : Nat} (S : Fin n → Bool) {hs : List (Fin n)} {w : Fin n}
    (hw : w ∉ hs) : clearHoles S hs w = S w := by
  simp [clearHoles, hw]

@[simp] theorem setTrue_self {n : Nat} (S : Fin n → Bool) (x : Fin n) :
    setTrue S x x = true := by
  simp [setTrue]

@[simp] theorem setTrue_ne {n : Nat} (S : Fin n → Bool) {x w : Fin n} (hw : w ≠ x) :
    setTrue S x w = S w := by
  simp [setTrue, hw]

/-! ## Move Gadgets G1–G9 -/

/-- **Gadget G1 (2-Move Hole-Splitting at `r`)**:
    `x₁' → x₁ → r`, then `x₂ → r → x₁`.
    Leaves `r` a hole, creates holes at `x₁'` and `x₂`, keeps `x₁` filled. -/
theorem gadget_G1 {n : Nat} {G : SimpleGraph n} {S : Fin n → Bool}
    {r x₁ x₁' x₂ : Fin n}
    (hr1 : G.adj r x₁) (h11' : G.adj x₁ x₁') (hr2 : G.adj r x₂)
    (hSr : S r = false) (hS1 : S x₁ = true) (hS1' : S x₁' = true) (hS2 : S x₂ = true)
    (hne21 : x₂ ≠ x₁) (hne21' : x₂ ≠ x₁') :
    Reach G S (clearHoles S [x₁', x₂]) := by
  have h1r : x₁ ≠ r := fun h => by rw [h, hSr] at hS1; exact Bool.noConfusion hS1
  have h1'r : x₁' ≠ r := fun h => by rw [h, hSr] at hS1'; exact Bool.noConfusion hS1'
  have h2r : x₂ ≠ r := fun h => by rw [h, hSr] at hS2; exact Bool.noConfusion hS2
  have h11'_ne : x₁ ≠ x₁' := G.ne_of_adj h11'
  let S₁ := moveCfg S x₁' x₁ r
  have hr1' : Reach G S S₁ :=
    (Reach.refl S).move x₁' x₁ r (G.symm h11') (G.symm hr1) hS1' hS1 hSr
  have hS₁2 : S₁ x₂ = true := by
    dsimp only [S₁]; rw [moveCfg_other S hne21' hne21 h2r]; exact hS2
  have hS₁r : S₁ r = true := moveCfg_z S h1'r h1r
  have hS₁1 : S₁ x₁ = false := moveCfg_y S h11'_ne.symm
  have hr2' : Reach G S (moveCfg S₁ x₂ r x₁) :=
    hr1'.move x₂ r x₁ (G.symm hr2) hr1 hS₁2 hS₁r hS₁1
  have heq : moveCfg S₁ x₂ r x₁ = clearHoles S [x₁', x₂] := by
    funext w
    by_cases hw1' : w = x₁'
    · subst hw1'
      rw [clearHoles_mem _ (by simp)]
      rw [moveCfg_other S₁ hne21'.symm h1'r (Ne.symm h11'_ne)]
      exact moveCfg_x S _ _ _
    · by_cases hw2 : w = x₂
      · subst hw2
        rw [clearHoles_mem _ (by simp)]
        exact moveCfg_x S₁ _ _ _
      · rw [clearHoles_not_mem _ (by simp [hw1', hw2])]
        by_cases hwr : w = r
        · subst hwr; rw [moveCfg_y S₁ h2r, hSr]
        · by_cases hw1 : w = x₁
          · subst hw1; rw [moveCfg_z S₁ hne21 h1r.symm, hS1]
          · rw [moveCfg_other S₁ hw2 hwr hw1]; dsimp only [S₁]; rw [moveCfg_other S hw1' hw1 hwr]
  rwa [heq] at hr2'

/-- **Gadget G2 (3-Move Edge-to-Pair Splitting from hole `u` across `uv`)**:
    `b₁ → v → u`, then `b₂' → b₂ → v`, then `u → v → b₂`.
    Both `u` and `v` end as holes; `b₁` and `b₂'` become holes; `b₂` stays filled. -/
theorem gadget_G2 {n : Nat} {G : SimpleGraph n} {S : Fin n → Bool}
    {u v b₁ b₂ b₂' : Fin n}
    (huv : G.adj u v) (hvb1 : G.adj v b₁) (hvb2 : G.adj v b₂) (hb22' : G.adj b₂ b₂')
    (hSu : S u = false) (hSv : S v = true)
    (hSb1 : S b₁ = true) (hSb2 : S b₂ = true) (hSb2' : S b₂' = true)
    (hb12 : b₁ ≠ b₂) (hb12' : b₁ ≠ b₂') (hb2'v : b₂' ≠ v) :
    Reach G S (clearHoles S [v, b₁, b₂']) := by
  have huv_ne : u ≠ v := G.ne_of_adj huv
  have hvb1_ne : v ≠ b₁ := G.ne_of_adj hvb1
  have hvb2_ne : v ≠ b₂ := G.ne_of_adj hvb2
  have hb22'_ne : b₂ ≠ b₂' := G.ne_of_adj hb22'
  have hub1 : u ≠ b₁ := fun h => by rw [← h, hSu] at hSb1; exact Bool.noConfusion hSb1
  have hub2 : u ≠ b₂ := fun h => by rw [← h, hSu] at hSb2; exact Bool.noConfusion hSb2
  have hub2' : u ≠ b₂' := fun h => by rw [← h, hSu] at hSb2'; exact Bool.noConfusion hSb2'
  let S₁ := moveCfg S b₁ v u
  have hr1 : Reach G S S₁ :=
    (Reach.refl S).move b₁ v u (G.symm hvb1) (G.symm huv) hSb1 hSv hSu
  have hS₁b2' : S₁ b₂' = true := by
    dsimp only [S₁]; rw [moveCfg_other S hb12'.symm hb2'v hub2'.symm]; exact hSb2'
  have hS₁b2 : S₁ b₂ = true := by
    dsimp only [S₁]; rw [moveCfg_other S hb12.symm hvb2_ne.symm hub2.symm]; exact hSb2
  have hS₁v : S₁ v = false := moveCfg_y S hvb1_ne.symm
  let S₂ := moveCfg S₁ b₂' b₂ v
  have hr2 : Reach G S S₂ :=
    hr1.move b₂' b₂ v (G.symm hb22') (G.symm hvb2) hS₁b2' hS₁b2 hS₁v
  have hS₂u : S₂ u = true := by
    dsimp only [S₂, S₁]
    rw [moveCfg_other _ hub2' hub2 huv_ne]
    exact moveCfg_z S hub1.symm huv_ne.symm
  have hS₂v : S₂ v = true := moveCfg_z S₁ hb2'v hvb2_ne.symm
  have hS₂b2 : S₂ b₂ = false := moveCfg_y S₁ hb22'_ne.symm
  let S₃ := moveCfg S₂ u v b₂
  have hr3 : Reach G S S₃ := hr2.move u v b₂ huv hvb2 hS₂u hS₂v hS₂b2
  have heq : S₃ = clearHoles S [v, b₁, b₂'] := by
    funext w
    dsimp only [S₃]
    by_cases hwv : w = v
    · subst hwv
      rw [clearHoles_mem _ (by simp)]
      exact moveCfg_y S₂ huv_ne
    · by_cases hwb1 : w = b₁
      · subst hwb1
        rw [clearHoles_mem _ (by simp)]
        rw [moveCfg_other S₂ hub1.symm hvb1_ne.symm hb12]
        dsimp only [S₂]
        rw [moveCfg_other S₁ hb12' hb12 hvb1_ne.symm]
        exact moveCfg_x S _ _ _
      · by_cases hwb2' : w = b₂'
        · subst hwb2'
          rw [clearHoles_mem _ (by simp)]
          rw [moveCfg_other S₂ hub2'.symm hb2'v hb22'_ne.symm]
          exact moveCfg_x S₁ _ _ _
        · rw [clearHoles_not_mem _ (by simp [hwv, hwb1, hwb2'])]
          by_cases hwu : w = u
          · subst hwu; rw [moveCfg_x S₂, hSu]
          · by_cases hwb2 : w = b₂
            · subst hwb2; rw [moveCfg_z S₂ hub2 hvb2_ne, hSb2]
            · rw [moveCfg_other S₂ hwu hwv hwb2]
              dsimp only [S₂]
              rw [moveCfg_other S₁ hwb2' hwb2 hwv]
              dsimp only [S₁]
              rw [moveCfg_other S hwb1 hwv hwu]
  rwa [heq] at hr3

/-- **Gadget G3 (4-Move Bridge-Splitting `(x; B₁, B₂)` from hole `v` across `uv`)**:
    `x → u → v`, then `b₁ → v → u`, then `b₂' → b₂ → v`, then `v → u → x`.
    Both `u` and `v` end as holes; `x` returns to filled; `b₁, b₂, b₂'` become holes
    (so `B₁` gets single hole `{b₁}` and `B₂` gets adjacent holes `{b₂, b₂'}`). -/
theorem gadget_G3 {n : Nat} {G : SimpleGraph n} {S : Fin n → Bool}
    {v u x b₁ b₂ b₂' : Fin n}
    (huv : G.adj u v) (hxu : G.adj x u)
    (hvb1 : G.adj v b₁) (hvb2 : G.adj v b₂) (hb22' : G.adj b₂ b₂')
    (hSv : S v = false) (hSu : S u = true) (hSx : S x = true)
    (hSb1 : S b₁ = true) (hSb2 : S b₂ = true) (hSb2' : S b₂' = true)
    (hxb1 : x ≠ b₁) (hxb2 : x ≠ b₂) (hxb2' : x ≠ b₂')
    (hub1 : u ≠ b₁) (hub2 : u ≠ b₂) (hub2' : u ≠ b₂')
    (hb12 : b₁ ≠ b₂) (hb12' : b₁ ≠ b₂') (hb2'v : b₂' ≠ v) :
    Reach G S (clearHoles S [u, b₁, b₂, b₂']) := by
  have huv_ne : u ≠ v := G.ne_of_adj huv
  have hxu_ne : x ≠ u := G.ne_of_adj hxu
  have hxv_ne : x ≠ v := fun h => by rw [h, hSv] at hSx; exact Bool.noConfusion hSx
  have hvb1_ne : v ≠ b₁ := G.ne_of_adj hvb1
  have hvb2_ne : v ≠ b₂ := G.ne_of_adj hvb2
  have hb22'_ne : b₂ ≠ b₂' := G.ne_of_adj hb22'
  let S₁ := moveCfg S x u v
  have hr1 : Reach G S S₁ := (Reach.refl S).move x u v hxu huv hSx hSu hSv
  have hS₁b1 : S₁ b₁ = true := by
    dsimp only [S₁]; rw [moveCfg_other S hxb1.symm hub1.symm hvb1_ne.symm]; exact hSb1
  have hS₁v : S₁ v = true := moveCfg_z S hxv_ne huv_ne
  have hS₁u : S₁ u = false := moveCfg_y S hxu_ne
  let S₂ := moveCfg S₁ b₁ v u
  have hr2 : Reach G S S₂ :=
    hr1.move b₁ v u (G.symm hvb1) (G.symm huv) hS₁b1 hS₁v hS₁u
  have hS₂b2' : S₂ b₂' = true := by
    dsimp only [S₂]
    rw [moveCfg_other S₁ hb12'.symm hb2'v hub2'.symm]
    dsimp only [S₁]
    rw [moveCfg_other S hxb2'.symm hub2'.symm hb2'v]; exact hSb2'
  have hS₂b2 : S₂ b₂ = true := by
    dsimp only [S₂]
    rw [moveCfg_other S₁ hb12.symm hvb2_ne.symm hub2.symm]
    dsimp only [S₁]
    rw [moveCfg_other S hxb2.symm hub2.symm hvb2_ne.symm]; exact hSb2
  have hS₂v : S₂ v = false := moveCfg_y S₁ hvb1_ne.symm
  let S₃ := moveCfg S₂ b₂' b₂ v
  have hr3 : Reach G S S₃ :=
    hr2.move b₂' b₂ v (G.symm hb22') (G.symm hvb2) hS₂b2' hS₂b2 hS₂v
  have hS₃v : S₃ v = true := moveCfg_z S₂ hb2'v hvb2_ne.symm
  have hS₃u : S₃ u = true := by
    dsimp only [S₃]
    rw [moveCfg_other S₂ hub2' hub2 huv_ne]
    exact moveCfg_z S₁ hub1.symm huv_ne.symm
  have hS₃x : S₃ x = false := by
    dsimp only [S₃]
    rw [moveCfg_other S₂ hxb2' hxb2 hxv_ne]
    dsimp only [S₂]
    rw [moveCfg_other S₁ hxb1 hxv_ne hxu_ne]
    exact moveCfg_x S _ _ _
  let S₄ := moveCfg S₃ v u x
  have hr4 : Reach G S S₄ :=
    hr3.move v u x (G.symm huv) (G.symm hxu) hS₃v hS₃u hS₃x
  have heq : S₄ = clearHoles S [u, b₁, b₂, b₂'] := by
    funext w
    dsimp only [S₄]
    by_cases hwu : w = u
    · subst hwu
      rw [clearHoles_mem _ (by simp)]
      exact moveCfg_y S₃ huv_ne.symm
    · by_cases hwb1 : w = b₁
      · subst hwb1
        rw [clearHoles_mem _ (by simp)]
        rw [moveCfg_other S₃ hvb1_ne.symm hub1.symm hxb1.symm]
        dsimp only [S₃]
        rw [moveCfg_other S₂ hb12' hb12 hvb1_ne.symm]
        exact moveCfg_x S₁ _ _ _
      · by_cases hwb2 : w = b₂
        · subst hwb2
          rw [clearHoles_mem _ (by simp)]
          rw [moveCfg_other S₃ hvb2_ne.symm hub2.symm hxb2.symm]
          exact moveCfg_y S₂ hb22'_ne.symm
        · by_cases hwb2' : w = b₂'
          · subst hwb2'
            rw [clearHoles_mem _ (by simp)]
            rw [moveCfg_other S₃ hb2'v hub2'.symm hxb2'.symm]
            exact moveCfg_x S₂ _ _ _
          · rw [clearHoles_not_mem _ (by simp [hwu, hwb1, hwb2, hwb2'])]
            by_cases hwv : w = v
            · subst hwv; rw [moveCfg_x S₃, hSv]
            · by_cases hwx : w = x
              · subst hwx; rw [moveCfg_z S₃ hxv_ne.symm hxu_ne.symm, hSx]
              · rw [moveCfg_other S₃ hwv hwu hwx]
                dsimp only [S₃]; rw [moveCfg_other S₂ hwb2' hwb2 hwv]
                dsimp only [S₂]; rw [moveCfg_other S₁ hwb1 hwv hwu]
                dsimp only [S₁]; rw [moveCfg_other S hwx hwu hwv]
  rwa [heq] at hr4

/-- **Gadget G4 (4-Move `(A₁, A₂; B₁)`-Splitting from hole `u` across `uv`)**:
    `b₁ → v → u`, then `a₁ → u → v`, then `a₂' → a₂ → u`, then `v → u → a₂`.
    Both `u` and `v` end as holes; `b₁, a₁, a₂'` become holes; `a₂` stays filled. -/
theorem gadget_G4 {n : Nat} {G : SimpleGraph n} {S : Fin n → Bool}
    {u v a₁ a₂ a₂' b₁ : Fin n}
    (huv : G.adj u v) (hua1 : G.adj u a₁) (hua2 : G.adj u a₂)
    (ha22' : G.adj a₂ a₂') (hvb1 : G.adj v b₁)
    (hSu : S u = false) (hSv : S v = true)
    (hSa1 : S a₁ = true) (hSa2 : S a₂ = true) (hSa2' : S a₂' = true) (hSb1 : S b₁ = true)
    (hva1 : v ≠ a₁) (hva2 : v ≠ a₂) (hva2' : v ≠ a₂')
    (hb1a1 : b₁ ≠ a₁) (hb1a2 : b₁ ≠ a₂) (hb1a2' : b₁ ≠ a₂')
    (ha12 : a₁ ≠ a₂) (ha12' : a₁ ≠ a₂') :
    Reach G S (clearHoles S [v, b₁, a₁, a₂']) := by
  have huv_ne : u ≠ v := G.ne_of_adj huv
  have hua1_ne : u ≠ a₁ := G.ne_of_adj hua1
  have hua2_ne : u ≠ a₂ := G.ne_of_adj hua2
  have ha22'_ne : a₂ ≠ a₂' := G.ne_of_adj ha22'
  have hvb1_ne : v ≠ b₁ := G.ne_of_adj hvb1
  have hub1 : u ≠ b₁ := fun h => by rw [← h, hSu] at hSb1; exact Bool.noConfusion hSb1
  have hua2' : u ≠ a₂' := fun h => by rw [← h, hSu] at hSa2'; exact Bool.noConfusion hSa2'
  let S₁ := moveCfg S b₁ v u
  have hr1 : Reach G S S₁ :=
    (Reach.refl S).move b₁ v u (G.symm hvb1) (G.symm huv) hSb1 hSv hSu
  have hS₁a1 : S₁ a₁ = true := by
    dsimp only [S₁]; rw [moveCfg_other S hb1a1.symm hva1.symm hua1_ne.symm]; exact hSa1
  have hS₁u : S₁ u = true := moveCfg_z S hub1.symm huv_ne.symm
  have hS₁v : S₁ v = false := moveCfg_y S hvb1_ne.symm
  let S₂ := moveCfg S₁ a₁ u v
  have hr2 : Reach G S S₂ :=
    hr1.move a₁ u v (G.symm hua1) huv hS₁a1 hS₁u hS₁v
  have hS₂a2' : S₂ a₂' = true := by
    dsimp only [S₂]
    rw [moveCfg_other S₁ ha12'.symm hua2'.symm hva2'.symm]
    dsimp only [S₁]
    rw [moveCfg_other S hb1a2'.symm hva2'.symm hua2'.symm]; exact hSa2'
  have hS₂a2 : S₂ a₂ = true := by
    dsimp only [S₂]
    rw [moveCfg_other S₁ ha12.symm hua2_ne.symm hva2.symm]
    dsimp only [S₁]
    rw [moveCfg_other S hb1a2.symm hva2.symm hua2_ne.symm]; exact hSa2
  have hS₂u : S₂ u = false := moveCfg_y S₁ hua1_ne.symm
  let S₃ := moveCfg S₂ a₂' a₂ u
  have hr3 : Reach G S S₃ :=
    hr2.move a₂' a₂ u (G.symm ha22') (G.symm hua2) hS₂a2' hS₂a2 hS₂u
  have hS₃v : S₃ v = true := by
    dsimp only [S₃]
    rw [moveCfg_other S₂ hva2' hva2 huv_ne.symm]
    exact moveCfg_z S₁ hva1.symm huv_ne
  have hS₃u : S₃ u = true := moveCfg_z S₂ hua2'.symm hua2_ne.symm
  have hS₃a2 : S₃ a₂ = false := moveCfg_y S₂ ha22'_ne.symm
  let S₄ := moveCfg S₃ v u a₂
  have hr4 : Reach G S S₄ :=
    hr3.move v u a₂ (G.symm huv) hua2 hS₃v hS₃u hS₃a2
  have heq : S₄ = clearHoles S [v, b₁, a₁, a₂'] := by
    funext w
    dsimp only [S₄]
    by_cases hwv : w = v
    · subst hwv
      rw [clearHoles_mem _ (by simp)]
      exact moveCfg_x S₃ _ _ _
    · by_cases hwb1 : w = b₁
      · subst hwb1
        rw [clearHoles_mem _ (by simp)]
        rw [moveCfg_other S₃ hvb1_ne.symm hub1.symm hb1a2]
        dsimp only [S₃]; rw [moveCfg_other S₂ hb1a2' hb1a2 hub1.symm]
        dsimp only [S₂]; rw [moveCfg_other S₁ hb1a1 hub1.symm hvb1_ne.symm]
        exact moveCfg_x S _ _ _
      · by_cases hwa1 : w = a₁
        · subst hwa1
          rw [clearHoles_mem _ (by simp)]
          rw [moveCfg_other S₃ hva1.symm hua1_ne.symm ha12]
          dsimp only [S₃]; rw [moveCfg_other S₂ ha12' ha12 hua1_ne.symm]
          exact moveCfg_x S₁ _ _ _
        · by_cases hwa2' : w = a₂'
          · subst hwa2'
            rw [clearHoles_mem _ (by simp)]
            rw [moveCfg_other S₃ hva2'.symm hua2'.symm ha22'_ne.symm]
            exact moveCfg_x S₂ _ _ _
          · rw [clearHoles_not_mem _ (by simp [hwv, hwb1, hwa1, hwa2'])]
            by_cases hwu : w = u
            · rw [hwu]; rw [moveCfg_y S₃ huv_ne.symm, hSu]
            · by_cases hwa2 : w = a₂
              · rw [hwa2]; rw [moveCfg_z S₃ hva2 hua2_ne, hSa2]
              · rw [moveCfg_other S₃ hwv hwu hwa2]
                dsimp only [S₃]; rw [moveCfg_other S₂ hwa2' hwa2 hwu]
                dsimp only [S₂]; rw [moveCfg_other S₁ hwa1 hwu hwv]
                dsimp only [S₁]; rw [moveCfg_other S hwb1 hwv hwu]
  rwa [heq] at hr4

/-- **Gadget G5 (3-Move `l_v`-Sacrifice Splitting from hole `u` across `uv`)**:
    Specialization of G2 with `l_v` in place of `b₁`. -/
theorem gadget_G5 {n : Nat} {G : SimpleGraph n} {S : Fin n → Bool}
    {u v lv b₁ b₁' : Fin n}
    (huv : G.adj u v) (hvlv : G.adj v lv) (hvb1 : G.adj v b₁) (hb11' : G.adj b₁ b₁')
    (hSu : S u = false) (hSv : S v = true)
    (hSlv : S lv = true) (hSb1 : S b₁ = true) (hSb1' : S b₁' = true)
    (hlvb1 : lv ≠ b₁) (hlvb1' : lv ≠ b₁') (hb1'v : b₁' ≠ v) :
    Reach G S (clearHoles S [v, lv, b₁']) :=
  gadget_G2 huv hvlv hvb1 hb11' hSu hSv hSlv hSb1 hSb1' hlvb1 hlvb1' hb1'v

/-- **Gadget G6 (3-Move Neighbor-to-Pair Splitting from hole `v`)**:
    Specialization of G2 with `(u, v) := (v, u)`. -/
theorem gadget_G6 {n : Nat} {G : SimpleGraph n} {S : Fin n → Bool}
    {v u a₁ a₂ a₂' : Fin n}
    (hvu : G.adj v u) (hua1 : G.adj u a₁) (hua2 : G.adj u a₂) (ha22' : G.adj a₂ a₂')
    (hSv : S v = false) (hSu : S u = true)
    (hSa1 : S a₁ = true) (hSa2 : S a₂ = true) (hSa2' : S a₂' = true)
    (ha12 : a₁ ≠ a₂) (ha12' : a₁ ≠ a₂') (ha2'u : a₂' ≠ u) :
    Reach G S (clearHoles S [u, a₁, a₂']) :=
  gadget_G2 hvu hua1 hua2 ha22' hSv hSu hSa1 hSa2 hSa2' ha12 ha12' ha2'u

/-- **Gadget G7 (4-Move `(C₁, C₂, C₃)`-Splitting at hole `r`)**:
    Applies G1 to `(c₁, c₂)` at `r`, then `c₃' → c₃ → r`, then `c₁ → r → c₃`.
    Leaves `r` a hole; `C₁` gets `{c₁, c₁'}`; `C₂` gets `{c₂}`; `C₃` gets `{c₃'}`. -/
theorem gadget_G7 {n : Nat} {G : SimpleGraph n} {S : Fin n → Bool}
    {r c₁ c₁' c₂ c₃ c₃' : Fin n}
    (hrc1 : G.adj r c₁) (hc11' : G.adj c₁ c₁') (hrc2 : G.adj r c₂)
    (hrc3 : G.adj r c₃) (hc33' : G.adj c₃ c₃')
    (hSr : S r = false) (hSc1 : S c₁ = true) (hSc1' : S c₁' = true)
    (hSc2 : S c₂ = true) (hSc3 : S c₃ = true) (hSc3' : S c₃' = true)
    (hc21 : c₂ ≠ c₁) (hc21' : c₂ ≠ c₁')
    (hc31 : c₃ ≠ c₁) (hc31' : c₃ ≠ c₁') (hc32 : c₃ ≠ c₂)
    (hc3'1 : c₃' ≠ c₁) (hc3'1' : c₃' ≠ c₁') (hc3'2 : c₃' ≠ c₂) :
    Reach G S (clearHoles S [c₁, c₁', c₂, c₃']) := by
  have hc1r : c₁ ≠ r := fun h => by rw [h, hSr] at hSc1; exact Bool.noConfusion hSc1
  have hc1'r : c₁' ≠ r := fun h => by rw [h, hSr] at hSc1'; exact Bool.noConfusion hSc1'
  have hc2r : c₂ ≠ r := fun h => by rw [h, hSr] at hSc2; exact Bool.noConfusion hSc2
  have hc3r : c₃ ≠ r := fun h => by rw [h, hSr] at hSc3; exact Bool.noConfusion hSc3
  have hc3'r : c₃' ≠ r := fun h => by rw [h, hSr] at hSc3'; exact Bool.noConfusion hSc3'
  have hc33'_ne : c₃ ≠ c₃' := G.ne_of_adj hc33'
  let S₁ := clearHoles S [c₁', c₂]
  have hr1 : Reach G S S₁ := gadget_G1 hrc1 hc11' hrc2 hSr hSc1 hSc1' hSc2 hc21 hc21'
  have hS₁3' : S₁ c₃' = true := by
    dsimp only [S₁]; rw [clearHoles_not_mem _ (by simp [hc3'1', hc3'2])]; exact hSc3'
  have hS₁3 : S₁ c₃ = true := by
    dsimp only [S₁]; rw [clearHoles_not_mem _ (by simp [hc31', hc32])]; exact hSc3
  have hS₁r : S₁ r = false := by
    dsimp only [S₁]; rw [clearHoles_not_mem _ (by simp [hc1'r.symm, hc2r.symm])]; exact hSr
  let S₂ := moveCfg S₁ c₃' c₃ r
  have hr2 : Reach G S S₂ :=
    hr1.move c₃' c₃ r (G.symm hc33') (G.symm hrc3) hS₁3' hS₁3 hS₁r
  have hS₂c1 : S₂ c₁ = true := by
    dsimp only [S₂]
    rw [moveCfg_other S₁ hc3'1.symm hc31.symm hc1r]
    dsimp only [S₁]
    rw [clearHoles_not_mem _ (by simp [G.ne_of_adj hc11', hc21.symm])]
    exact hSc1
  have hS₂r : S₂ r = true := moveCfg_z S₁ hc3'r hc3r
  have hS₂c3 : S₂ c₃ = false := moveCfg_y S₁ hc33'_ne.symm
  let S₃ := moveCfg S₂ c₁ r c₃
  have hr3 : Reach G S S₃ := hr2.move c₁ r c₃ (G.symm hrc1) hrc3 hS₂c1 hS₂r hS₂c3
  have heq : S₃ = clearHoles S [c₁, c₁', c₂, c₃'] := by
    funext w
    dsimp only [S₃]
    by_cases hwc1 : w = c₁
    · subst hwc1
      rw [clearHoles_mem _ (by simp)]
      exact moveCfg_x S₂ _ _ _
    · by_cases hwc1' : w = c₁'
      · subst hwc1'
        rw [clearHoles_mem _ (by simp)]
        rw [moveCfg_other S₂ hwc1 hc1'r hc31'.symm]
        dsimp only [S₂]
        rw [moveCfg_other S₁ hc3'1'.symm hc31'.symm hc1'r]
        exact clearHoles_mem S (by simp)
      · by_cases hwc2 : w = c₂
        · subst hwc2
          rw [clearHoles_mem _ (by simp)]
          rw [moveCfg_other S₂ hc21 hc2r hc32.symm]
          dsimp only [S₂]
          rw [moveCfg_other S₁ hc3'2.symm hc32.symm hc2r]
          exact clearHoles_mem S (by simp)
        · by_cases hwc3' : w = c₃'
          · subst hwc3'
            rw [clearHoles_mem _ (by simp)]
            rw [moveCfg_other S₂ hc3'1 hc3'r hc33'_ne.symm]
            exact moveCfg_x S₁ _ _ _
          · rw [clearHoles_not_mem _ (by simp [hwc1, hwc1', hwc2, hwc3'])]
            by_cases hwr : w = r
            · subst hwr; rw [moveCfg_y S₂ hc1r, hSr]
            · by_cases hwc3 : w = c₃
              · subst hwc3; rw [moveCfg_z S₂ hc31.symm hc3r.symm, hSc3]
              · rw [moveCfg_other S₂ hwc1 hwr hwc3]
                dsimp only [S₂]; rw [moveCfg_other S₁ hwc3' hwc3 hwr]
                dsimp only [S₁]; rw [clearHoles_not_mem _ (by simp [hwc1', hwc2])]
  rwa [heq] at hr3

/-- **Gadget G8 Prefix (3 moves)**:
    `d₁ → c₁ → r`, then `l₁ → r → c₁`, then `d₂ → c₁ → r`.
    Reaches state with `r` filled and `c₁, l₁, d₁, d₂` holes. -/
theorem gadget_G8_prefix {n : Nat} {G : SimpleGraph n} {S : Fin n → Bool}
    {r l₁ c₁ d₁ d₂ : Fin n}
    (hrl1 : G.adj r l₁) (hrc1 : G.adj r c₁) (hc1d1 : G.adj c₁ d₁) (hc1d2 : G.adj c₁ d₂)
    (hSr : S r = false) (hSl1 : S l₁ = true) (hSc1 : S c₁ = true)
    (hSd1 : S d₁ = true) (hSd2 : S d₂ = true)
    (hl1c1 : l₁ ≠ c₁) (hl1d1 : l₁ ≠ d₁) (hl1d2 : l₁ ≠ d₂) (hd12 : d₁ ≠ d₂) :
    Reach G S (setTrue (clearHoles S [c₁, l₁, d₁, d₂]) r) := by
  have hrl1_ne : r ≠ l₁ := G.ne_of_adj hrl1
  have hrc1_ne : r ≠ c₁ := G.ne_of_adj hrc1
  have hc1d1_ne : c₁ ≠ d₁ := G.ne_of_adj hc1d1
  have hc1d2_ne : c₁ ≠ d₂ := G.ne_of_adj hc1d2
  have hd1r : d₁ ≠ r := fun h => by rw [h, hSr] at hSd1; exact Bool.noConfusion hSd1
  have hd2r : d₂ ≠ r := fun h => by rw [h, hSr] at hSd2; exact Bool.noConfusion hSd2
  let S₁ := moveCfg S d₁ c₁ r
  have hr1 : Reach G S S₁ :=
    (Reach.refl S).move d₁ c₁ r (G.symm hc1d1) (G.symm hrc1) hSd1 hSc1 hSr
  have hS₁l1 : S₁ l₁ = true := by
    dsimp only [S₁]; rw [moveCfg_other S hl1d1 hl1c1 hrl1_ne.symm]; exact hSl1
  have hS₁r : S₁ r = true := moveCfg_z S hd1r hrc1_ne.symm
  have hS₁c1 : S₁ c₁ = false := moveCfg_y S hc1d1_ne.symm
  let S₂ := moveCfg S₁ l₁ r c₁
  have hr2 : Reach G S S₂ :=
    hr1.move l₁ r c₁ (G.symm hrl1) hrc1 hS₁l1 hS₁r hS₁c1
  have hS₂d2 : S₂ d₂ = true := by
    dsimp only [S₂]; rw [moveCfg_other S₁ hl1d2.symm hd2r hc1d2_ne.symm]
    dsimp only [S₁]; rw [moveCfg_other S hd12.symm hc1d2_ne.symm hd2r]; exact hSd2
  have hS₂c1 : S₂ c₁ = true := moveCfg_z S₁ hl1c1 hrc1_ne
  have hS₂r : S₂ r = false := moveCfg_y S₁ hrl1_ne.symm
  let S₃ := moveCfg S₂ d₂ c₁ r
  have hr3 : Reach G S S₃ :=
    hr2.move d₂ c₁ r (G.symm hc1d2) (G.symm hrc1) hS₂d2 hS₂c1 hS₂r
  have heq : S₃ = setTrue (clearHoles S [c₁, l₁, d₁, d₂]) r := by
    funext w
    dsimp only [S₃]
    by_cases hwr : w = r
    · subst hwr
      rw [setTrue_self]
      exact moveCfg_z S₂ hd2r hrc1_ne.symm
    · rw [setTrue_ne _ hwr]
      by_cases hwc1 : w = c₁
      · subst hwc1
        rw [clearHoles_mem _ (by simp)]
        exact moveCfg_y S₂ hc1d2_ne.symm
      · by_cases hwl1 : w = l₁
        · subst hwl1
          rw [clearHoles_mem _ (by simp)]
          rw [moveCfg_other S₂ hl1d2 hl1c1 hwr]
          exact moveCfg_x S₁ _ _ _
        · by_cases hwd1 : w = d₁
          · subst hwd1
            rw [clearHoles_mem _ (by simp)]
            rw [moveCfg_other S₂ hd12 hwc1 hwr]
            dsimp only [S₂]; rw [moveCfg_other S₁ hl1d1.symm hwr hwc1]
            exact moveCfg_x S _ _ _
          · by_cases hwd2 : w = d₂
            · subst hwd2
              rw [clearHoles_mem _ (by simp)]
              exact moveCfg_x S₂ _ _ _
            · rw [clearHoles_not_mem _ (by simp [hwc1, hwl1, hwd1, hwd2])]
              rw [moveCfg_other S₂ hwd2 hwc1 hwr]
              dsimp only [S₂]; rw [moveCfg_other S₁ hwl1 hwr hwc1]
              dsimp only [S₁]; rw [moveCfg_other S hwd1 hwc1 hwr]
  rwa [heq] at hr3

/-- **Gadget G8 Suffix (2 moves)**:
    `d₃' → d₃ → c₁`, then `c₁ → r → l₁`.
    From `r` filled, `l₁, c₁` holes, `d₃, d₃'` filled, reaches `l₁` filled and `r, c₁, d₃, d₃'` holes. -/
theorem gadget_G8_suffix {n : Nat} {G : SimpleGraph n} {S : Fin n → Bool}
    {r l₁ c₁ d₃ d₃' : Fin n}
    (hrl1 : G.adj r l₁) (hrc1 : G.adj r c₁) (hc1d3 : G.adj c₁ d₃) (hd33' : G.adj d₃ d₃')
    (hSr : S r = true) (hSl1 : S l₁ = false) (hSc1 : S c₁ = false)
    (hSd3 : S d₃ = true) (hSd3' : S d₃' = true)
    (hl1c1 : l₁ ≠ c₁) (hd3r : d₃ ≠ r) (hd3'r : d₃' ≠ r) :
    Reach G S (setTrue (clearHoles S [r, d₃, d₃']) l₁) := by
  have hrl1_ne : r ≠ l₁ := G.ne_of_adj hrl1
  have hrc1_ne : r ≠ c₁ := G.ne_of_adj hrc1
  have hc1d3_ne : c₁ ≠ d₃ := G.ne_of_adj hc1d3
  have hd33'_ne : d₃ ≠ d₃' := G.ne_of_adj hd33'
  have hd3'c1 : d₃' ≠ c₁ := fun h => by rw [h, hSc1] at hSd3'; exact Bool.noConfusion hSd3'
  have hd3l1 : d₃ ≠ l₁ := fun h => by rw [h, hSl1] at hSd3; exact Bool.noConfusion hSd3
  have hd3'l1 : d₃' ≠ l₁ := fun h => by rw [h, hSl1] at hSd3'; exact Bool.noConfusion hSd3'
  let S₁ := moveCfg S d₃' d₃ c₁
  have hr1 : Reach G S S₁ :=
    (Reach.refl S).move d₃' d₃ c₁ (G.symm hd33') (G.symm hc1d3) hSd3' hSd3 hSc1
  have hS₁c1 : S₁ c₁ = true := moveCfg_z S hd3'c1 hc1d3_ne.symm
  have hS₁r : S₁ r = true := by
    dsimp only [S₁]; rw [moveCfg_other S hd3'r.symm hd3r.symm hrc1_ne]; exact hSr
  have hS₁l1 : S₁ l₁ = false := by
    dsimp only [S₁]; rw [moveCfg_other S hd3'l1.symm hd3l1.symm hl1c1]; exact hSl1
  let S₂ := moveCfg S₁ c₁ r l₁
  have hr2 : Reach G S S₂ :=
    hr1.move c₁ r l₁ (G.symm hrc1) hrl1 hS₁c1 hS₁r hS₁l1
  have heq : S₂ = setTrue (clearHoles S [r, d₃, d₃']) l₁ := by
    funext w
    dsimp only [S₂]
    by_cases hwl1 : w = l₁
    · subst hwl1
      rw [setTrue_self]
      exact moveCfg_z S₁ hl1c1.symm hrl1_ne
    · rw [setTrue_ne _ hwl1]
      by_cases hwr : w = r
      · subst hwr
        rw [clearHoles_mem _ (by simp)]
        exact moveCfg_y S₁ hrc1_ne.symm
      · by_cases hwd3 : w = d₃
        · subst hwd3
          rw [clearHoles_mem _ (by simp)]
          rw [moveCfg_other S₁ hc1d3_ne.symm hd3r hwl1]
          exact moveCfg_y S hd33'_ne.symm
        · by_cases hwd3' : w = d₃'
          · subst hwd3'
            rw [clearHoles_mem _ (by simp)]
            rw [moveCfg_other S₁ hd3'c1 hd3'r hwl1]
            exact moveCfg_x S _ _ _
          · rw [clearHoles_not_mem _ (by simp [hwr, hwd3, hwd3'])]
            by_cases hwc1 : w = c₁
            · subst hwc1; rw [moveCfg_x S₁, hSc1]
            · rw [moveCfg_other S₁ hwc1 hwr hwl1]
              dsimp only [S₁]; rw [moveCfg_other S hwd3' hwd3 hwc1]
  rwa [heq] at hr2

/-- **Gadget G9 Common Prefix (3 moves)**:
    `d₁ → c₁ → r`, then `l₁ → r → c₁`, then `e₁' → e₁ → d₁`.
    Reaches `clearHoles S [l₁, e₁, e₁']` (`r` stays `false`, `c₁, d₁` stay `true`). -/
theorem gadget_G9_prefix {n : Nat} {G : SimpleGraph n} {S : Fin n → Bool}
    {r l₁ c₁ d₁ e₁ e₁' : Fin n}
    (hrl1 : G.adj r l₁) (hrc1 : G.adj r c₁) (hc1d1 : G.adj c₁ d₁)
    (hd1e1 : G.adj d₁ e₁) (he11' : G.adj e₁ e₁')
    (hSr : S r = false) (hSl1 : S l₁ = true) (hSc1 : S c₁ = true)
    (hSd1 : S d₁ = true) (hSe1 : S e₁ = true) (hSe1' : S e₁' = true)
    (hl1c1 : l₁ ≠ c₁) (hl1d1 : l₁ ≠ d₁) (hl1e1 : l₁ ≠ e₁) (hl1e1' : l₁ ≠ e₁')
    (hc1e1 : c₁ ≠ e₁) (hc1e1' : c₁ ≠ e₁') (hd1e1' : d₁ ≠ e₁') :
    Reach G S (clearHoles S [l₁, e₁, e₁']) := by
  have hrl1_ne : r ≠ l₁ := G.ne_of_adj hrl1
  have hrc1_ne : r ≠ c₁ := G.ne_of_adj hrc1
  have hc1d1_ne : c₁ ≠ d₁ := G.ne_of_adj hc1d1
  have hd1e1_ne : d₁ ≠ e₁ := G.ne_of_adj hd1e1
  have he11'_ne : e₁ ≠ e₁' := G.ne_of_adj he11'
  have hd1r : d₁ ≠ r := fun h => by rw [h, hSr] at hSd1; exact Bool.noConfusion hSd1
  have he1r : e₁ ≠ r := fun h => by rw [h, hSr] at hSe1; exact Bool.noConfusion hSe1
  have he1'r : e₁' ≠ r := fun h => by rw [h, hSr] at hSe1'; exact Bool.noConfusion hSe1'
  let S₁ := moveCfg S d₁ c₁ r
  have hr1 : Reach G S S₁ :=
    (Reach.refl S).move d₁ c₁ r (G.symm hc1d1) (G.symm hrc1) hSd1 hSc1 hSr
  have hS₁l1 : S₁ l₁ = true := by
    dsimp only [S₁]; rw [moveCfg_other S hl1d1 hl1c1 hrl1_ne.symm]; exact hSl1
  have hS₁r : S₁ r = true := moveCfg_z S hd1r hrc1_ne.symm
  have hS₁c1 : S₁ c₁ = false := moveCfg_y S hc1d1_ne.symm
  let S₂ := moveCfg S₁ l₁ r c₁
  have hr2 : Reach G S S₂ :=
    hr1.move l₁ r c₁ (G.symm hrl1) hrc1 hS₁l1 hS₁r hS₁c1
  have hS₂e1' : S₂ e₁' = true := by
    dsimp only [S₂]; rw [moveCfg_other S₁ hl1e1'.symm he1'r hc1e1'.symm]
    dsimp only [S₁]; rw [moveCfg_other S hd1e1'.symm hc1e1'.symm he1'r]; exact hSe1'
  have hS₂e1 : S₂ e₁ = true := by
    dsimp only [S₂]; rw [moveCfg_other S₁ hl1e1.symm he1r hc1e1.symm]
    dsimp only [S₁]; rw [moveCfg_other S hd1e1_ne.symm hc1e1.symm he1r]; exact hSe1
  have hS₂d1 : S₂ d₁ = false := by
    dsimp only [S₂]; rw [moveCfg_other S₁ hl1d1.symm hd1r hc1d1_ne.symm]
    exact moveCfg_x S _ _ _
  let S₃ := moveCfg S₂ e₁' e₁ d₁
  have hr3 : Reach G S S₃ :=
    hr2.move e₁' e₁ d₁ (G.symm he11') (G.symm hd1e1) hS₂e1' hS₂e1 hS₂d1
  have heq : S₃ = clearHoles S [l₁, e₁, e₁'] := by
    funext w
    dsimp only [S₃]
    by_cases hwl1 : w = l₁
    · subst hwl1
      rw [clearHoles_mem _ (by simp)]
      rw [moveCfg_other S₂ hl1e1' hl1e1 hl1d1]
      exact moveCfg_x S₁ _ _ _
    · by_cases hwe1 : w = e₁
      · subst hwe1
        rw [clearHoles_mem _ (by simp)]
        exact moveCfg_y S₂ he11'_ne.symm
      · by_cases hwe1' : w = e₁'
        · subst hwe1'
          rw [clearHoles_mem _ (by simp)]
          exact moveCfg_x S₂ _ _ _
        · rw [clearHoles_not_mem _ (by simp [hwl1, hwe1, hwe1'])]
          by_cases hwr : w = r
          · subst hwr; rw [moveCfg_other S₂ he1'r.symm he1r.symm hd1r.symm]; exact (moveCfg_y S₁ hrl1_ne.symm).trans hSr.symm
          · by_cases hwc1 : w = c₁
            · subst hwc1; rw [moveCfg_other S₂ hc1e1' hc1e1 hc1d1_ne]; exact (moveCfg_z S₁ hl1c1 hrc1_ne).trans hSc1.symm
            · by_cases hwd1 : w = d₁
              · subst hwd1; rw [moveCfg_z S₂ hd1e1'.symm hd1e1_ne.symm, hSd1]
              · rw [moveCfg_other S₂ hwe1' hwe1 hwd1]
                dsimp only [S₂]; rw [moveCfg_other S₁ hwl1 hwr hwc1]
                dsimp only [S₁]; rw [moveCfg_other S hwd1 hwc1 hwr]
  rwa [heq] at hr3

/-- **Gadget G9 Option A (1 move from G9 prefix)**:
    `d₁ → c₁ → r`. Reaches `setTrue (clearHoles S [c₁, d₁]) r`. -/
theorem gadget_G9_optA {n : Nat} {G : SimpleGraph n} {S : Fin n → Bool}
    {r c₁ d₁ : Fin n}
    (hrc1 : G.adj r c₁) (hc1d1 : G.adj c₁ d₁)
    (hSd1 : S d₁ = true) (hSc1 : S c₁ = true) (hSr : S r = false) :
    Reach G S (setTrue (clearHoles S [c₁, d₁]) r) := by
  have hd1r : d₁ ≠ r := fun h => by rw [h, hSr] at hSd1; exact Bool.noConfusion hSd1
  have hrc1_ne : r ≠ c₁ := G.ne_of_adj hrc1
  have hc1d1_ne : c₁ ≠ d₁ := G.ne_of_adj hc1d1
  have hr1 := (Reach.refl S).move d₁ c₁ r (G.symm hc1d1) (G.symm hrc1) hSd1 hSc1 hSr
  have heq : moveCfg S d₁ c₁ r = setTrue (clearHoles S [c₁, d₁]) r := by
    funext w
    by_cases hwr : w = r
    · subst hwr; rw [setTrue_self]; exact moveCfg_z S hd1r hrc1_ne.symm
    · rw [setTrue_ne _ hwr]
      by_cases hwc1 : w = c₁
      · subst hwc1; rw [clearHoles_mem _ (by simp)]; exact moveCfg_y S hc1d1_ne.symm
      · by_cases hwd1 : w = d₁
        · subst hwd1; rw [clearHoles_mem _ (by simp)]; exact moveCfg_x S _ _ _
        · rw [clearHoles_not_mem _ (by simp [hwc1, hwd1]), moveCfg_other S hwd1 hwc1 hwr]
  rwa [heq] at hr1

/-- **Gadget G9 Option A' (2 moves from G9 prefix)**:
    `d₁ → c₁ → r`, then `l₂ → r → l₁`. Reaches `setTrue (clearHoles S [c₁, d₁, l₂]) l₁`. -/
theorem gadget_G9_optA' {n : Nat} {G : SimpleGraph n} {S : Fin n → Bool}
    {r l₁ l₂ c₁ d₁ : Fin n}
    (hrc1 : G.adj r c₁) (hc1d1 : G.adj c₁ d₁) (hrl2 : G.adj r l₂) (hrl1 : G.adj r l₁)
    (hSd1 : S d₁ = true) (hSc1 : S c₁ = true) (hSr : S r = false)
    (hSl2 : S l₂ = true) (hSl1 : S l₁ = false)
    (hl2d1 : l₂ ≠ d₁) (hl2c1 : l₂ ≠ c₁) (hl1c1 : l₁ ≠ c₁) :
    Reach G S (setTrue (clearHoles S [c₁, d₁, l₂]) l₁) := by
  have hd1r : d₁ ≠ r := fun h => by rw [h, hSr] at hSd1; exact Bool.noConfusion hSd1
  have hrc1_ne : r ≠ c₁ := G.ne_of_adj hrc1
  have hrl2_ne : r ≠ l₂ := G.ne_of_adj hrl2
  have hrl1_ne : r ≠ l₁ := G.ne_of_adj hrl1
  have hc1d1_ne : c₁ ≠ d₁ := G.ne_of_adj hc1d1
  have hl2l1 : l₂ ≠ l₁ := fun h => by rw [h, hSl1] at hSl2; exact Bool.noConfusion hSl2
  have hl1d1 : l₁ ≠ d₁ := fun h => by rw [h, hSd1] at hSl1; exact Bool.noConfusion hSl1
  let S₁ := setTrue (clearHoles S [c₁, d₁]) r
  have hr1 : Reach G S S₁ := gadget_G9_optA hrc1 hc1d1 hSd1 hSc1 hSr
  have hS₁l2 : S₁ l₂ = true := by
    dsimp only [S₁]; rw [setTrue_ne _ hrl2_ne.symm, clearHoles_not_mem _ (by simp [hl2c1, hl2d1])]; exact hSl2
  have hS₁r : S₁ r = true := setTrue_self _ r
  have hS₁l1 : S₁ l₁ = false := by
    dsimp only [S₁]; rw [setTrue_ne _ hrl1_ne.symm, clearHoles_not_mem _ (by simp [hl1c1, hl1d1])]; exact hSl1
  let S₂ := moveCfg S₁ l₂ r l₁
  have hr2 : Reach G S S₂ := hr1.move l₂ r l₁ (G.symm hrl2) hrl1 hS₁l2 hS₁r hS₁l1
  have heq : S₂ = setTrue (clearHoles S [c₁, d₁, l₂]) l₁ := by
    funext w
    dsimp only [S₂]
    by_cases hwl1 : w = l₁
    · subst hwl1; rw [setTrue_self]; exact moveCfg_z S₁ hl2l1 hrl1_ne
    · rw [setTrue_ne _ hwl1]
      by_cases hwc1 : w = c₁
      · subst hwc1
        rw [clearHoles_mem _ (by simp)]
        rw [moveCfg_other S₁ hl2c1.symm hrc1_ne.symm hwl1]
        dsimp only [S₁]; rw [setTrue_ne _ hrc1_ne.symm, clearHoles_mem _ (by simp)]
      · by_cases hwd1 : w = d₁
        · subst hwd1
          rw [clearHoles_mem _ (by simp)]
          rw [moveCfg_other S₁ hl2d1.symm hd1r hwl1]
          dsimp only [S₁]; rw [setTrue_ne _ hd1r, clearHoles_mem _ (by simp)]
        · by_cases hwl2 : w = l₂
          · subst hwl2; rw [clearHoles_mem _ (by simp)]; exact moveCfg_x S₁ _ _ _
          · rw [clearHoles_not_mem _ (by simp [hwc1, hwd1, hwl2])]
            by_cases hwr : w = r
            · subst hwr; rw [moveCfg_y S₁ hrl2_ne.symm, hSr]
            · rw [moveCfg_other S₁ hwl2 hwr hwl1]
              dsimp only [S₁]; rw [setTrue_ne _ hwr, clearHoles_not_mem _ (by simp [hwc1, hwd1])]
  rwa [heq] at hr2

/-- **Gadget G9 Option B (1 move from G9 prefix)**:
    `c₁ → d₁ → e₁`. Reaches `setTrue (clearHoles S [c₁, d₁]) e₁`. -/
theorem gadget_G9_optB {n : Nat} {G : SimpleGraph n} {S : Fin n → Bool}
    {c₁ d₁ e₁ : Fin n}
    (hc1d1 : G.adj c₁ d₁) (hd1e1 : G.adj d₁ e₁)
    (hSc1 : S c₁ = true) (hSd1 : S d₁ = true) (hSe1 : S e₁ = false) :
    Reach G S (setTrue (clearHoles S [c₁, d₁]) e₁) := by
  have hc1d1_ne : c₁ ≠ d₁ := G.ne_of_adj hc1d1
  have hd1e1_ne : d₁ ≠ e₁ := G.ne_of_adj hd1e1
  have hc1e1 : c₁ ≠ e₁ := fun h => by rw [h, hSe1] at hSc1; exact Bool.noConfusion hSc1
  have hr1 := (Reach.refl S).move c₁ d₁ e₁ hc1d1 hd1e1 hSc1 hSd1 hSe1
  have heq : moveCfg S c₁ d₁ e₁ = setTrue (clearHoles S [c₁, d₁]) e₁ := by
    funext w
    by_cases hwe1 : w = e₁
    · subst hwe1; rw [setTrue_self]; exact moveCfg_z S hc1e1 hd1e1_ne
    · rw [setTrue_ne _ hwe1]
      by_cases hwc1 : w = c₁
      · subst hwc1; rw [clearHoles_mem _ (by simp)]; exact moveCfg_x S _ _ _
      · by_cases hwd1 : w = d₁
        · subst hwd1; rw [clearHoles_mem _ (by simp)]; exact moveCfg_y S hc1d1_ne
        · rw [clearHoles_not_mem _ (by simp [hwc1, hwd1]), moveCfg_other S hwc1 hwd1 hwe1]
  rwa [heq] at hr1

/-- **Bridge Gadget for `(odd, 1)` case in `(⋄₂)`**:
    `a₁' → a₁ → u`, then `b₁' → b₁ → v`, then `u → v → b₁`.
    From `u, v` holes and `a₁, a₁', b₁, b₁'` filled, reaches `clearHoles S [a₁, a₁', b₁']`
    (`u, v` stay holes, `b₁` stays filled). -/
theorem gadget_bridge_odd_one {n : Nat} {G : SimpleGraph n} {S : Fin n → Bool}
    {u v a₁ a₁' b₁ b₁' : Fin n}
    (huv : G.adj u v) (hua1 : G.adj u a₁) (ha11' : G.adj a₁ a₁')
    (hvb1 : G.adj v b₁) (hb11' : G.adj b₁ b₁')
    (hSu : S u = false) (hSv : S v = false)
    (hSa1 : S a₁ = true) (hSa1' : S a₁' = true) (hSb1 : S b₁ = true) (hSb1' : S b₁' = true)
    (ha1b1 : a₁ ≠ b₁) (ha1b1' : a₁ ≠ b₁') (ha1'b1 : a₁' ≠ b₁) (ha1'b1' : a₁' ≠ b₁') :
    Reach G S (clearHoles S [a₁, a₁', b₁']) := by
  have huv_ne : u ≠ v := G.ne_of_adj huv
  have hua1_ne : u ≠ a₁ := G.ne_of_adj hua1
  have ha11'_ne : a₁ ≠ a₁' := G.ne_of_adj ha11'
  have hvb1_ne : v ≠ b₁ := G.ne_of_adj hvb1
  have hb11'_ne : b₁ ≠ b₁' := G.ne_of_adj hb11'
  have ha1'u : a₁' ≠ u := fun h => by rw [h, hSu] at hSa1'; exact Bool.noConfusion hSa1'
  have ha1'v : a₁' ≠ v := fun h => by rw [h, hSv] at hSa1'; exact Bool.noConfusion hSa1'
  have ha1v : a₁ ≠ v := fun h => by rw [h, hSv] at hSa1; exact Bool.noConfusion hSa1
  have hb1u : b₁ ≠ u := fun h => by rw [h, hSu] at hSb1; exact Bool.noConfusion hSb1
  have hb1'u : b₁' ≠ u := fun h => by rw [h, hSu] at hSb1'; exact Bool.noConfusion hSb1'
  have hb1'v : b₁' ≠ v := fun h => by rw [h, hSv] at hSb1'; exact Bool.noConfusion hSb1'
  let S₁ := moveCfg S a₁' a₁ u
  have hr1 : Reach G S S₁ :=
    (Reach.refl S).move a₁' a₁ u (G.symm ha11') (G.symm hua1) hSa1' hSa1 hSu
  have hS₁b1' : S₁ b₁' = true := by
    dsimp only [S₁]; rw [moveCfg_other S ha1'b1'.symm ha1b1'.symm hb1'u]; exact hSb1'
  have hS₁b1 : S₁ b₁ = true := by
    dsimp only [S₁]; rw [moveCfg_other S ha1'b1.symm ha1b1.symm hb1u]; exact hSb1
  have hS₁v : S₁ v = false := by
    dsimp only [S₁]; rw [moveCfg_other S ha1'v.symm ha1v.symm huv_ne.symm]; exact hSv
  let S₂ := moveCfg S₁ b₁' b₁ v
  have hr2 : Reach G S S₂ :=
    hr1.move b₁' b₁ v (G.symm hb11') (G.symm hvb1) hS₁b1' hS₁b1 hS₁v
  have hS₂u : S₂ u = true := by
    dsimp only [S₂]; rw [moveCfg_other S₁ hb1'u.symm hb1u.symm huv_ne]
    exact moveCfg_z S ha1'u hua1_ne.symm
  have hS₂v : S₂ v = true := moveCfg_z S₁ hb1'v hvb1_ne.symm
  have hS₂b1 : S₂ b₁ = false := moveCfg_y S₁ hb11'_ne.symm
  let S₃ := moveCfg S₂ u v b₁
  have hr3 : Reach G S S₃ := hr2.move u v b₁ huv hvb1 hS₂u hS₂v hS₂b1
  have heq : S₃ = clearHoles S [a₁, a₁', b₁'] := by
    funext w
    dsimp only [S₃]
    by_cases hwa1 : w = a₁
    · subst hwa1
      rw [clearHoles_mem _ (by simp)]
      rw [moveCfg_other S₂ hua1_ne.symm ha1v ha1b1]
      dsimp only [S₂]; rw [moveCfg_other S₁ ha1b1' ha1b1 ha1v]
      exact moveCfg_y S ha11'_ne.symm
    · by_cases hwa1' : w = a₁'
      · subst hwa1'
        rw [clearHoles_mem _ (by simp)]
        rw [moveCfg_other S₂ ha1'u ha1'v ha1'b1]
        dsimp only [S₂]; rw [moveCfg_other S₁ ha1'b1' ha1'b1 ha1'v]
        exact moveCfg_x S _ _ _
      · by_cases hwb1' : w = b₁'
        · subst hwb1'
          rw [clearHoles_mem _ (by simp)]
          rw [moveCfg_other S₂ hb1'u hb1'v hb11'_ne.symm]
          exact moveCfg_x S₁ _ _ _
        · rw [clearHoles_not_mem _ (by simp [hwa1, hwa1', hwb1'])]
          by_cases hwu : w = u
          · subst hwu; rw [moveCfg_x S₂, hSu]
          · by_cases hwv : w = v
            · subst hwv; rw [moveCfg_y S₂ huv_ne, hSv]
            · by_cases hwb1 : w = b₁
              · subst hwb1; rw [moveCfg_z S₂ hb1u.symm hvb1_ne, hSb1]
              · rw [moveCfg_other S₂ hwu hwv hwb1]
                dsimp only [S₂]; rw [moveCfg_other S₁ hwb1' hwb1 hwv]
                dsimp only [S₁]; rw [moveCfg_other S hwa1' hwa1 hwu]
  rwa [heq] at hr3

/-! ## Component Combinators and Isolated-Peg Helpers -/

theorem countP_ge_length_of_subset {n : Nat} (P : Fin n → Bool) (l : List (Fin n))
    (hnd : l.Nodup) (hsub : ∀ x ∈ l, P x = true) :
    l.length ≤ (List.finRange n).countP P := by
  have h1 : l.length = (List.finRange n).countP (fun v => decide (v ∈ l)) := by
    clear hsub
    induction l with
    | nil => simp
    | cons a t ih =>
      have hnd_t : t.Nodup := (List.nodup_cons.mp hnd).2
      have hna : a ∉ t := (List.nodup_cons.mp hnd).1
      have hdisj : ∀ v ∈ List.finRange n,
          ¬ (decide (v = a) = true ∧ decide (v ∈ t) = true) := by
        intro v _ ⟨h1, h2⟩
        simp at h1 h2
        subst h1
        exact hna h2
      have heq : (List.finRange n).countP (fun v => decide (v ∈ a :: t)) =
          (List.finRange n).countP (fun v => (decide (v = a) || decide (v ∈ t)) && true) := by
        apply countP_congr; intro v _; simp [List.mem_cons]
      have ha_cnt : (List.finRange n).countP (fun v => decide (v = a) && true) = 1 := by
        simpa using countP_singleton_eq_one a
      have ht_cnt : (List.finRange n).countP (fun v => decide (v ∈ t) && true) = t.length := by
        have := ih hnd_t
        rw [this]
        apply countP_congr; intro v _; simp
      rw [heq, countP_disjoint_or _ _ _ _ hdisj, ha_cnt, ht_cnt]
      simp [Nat.add_comm]
  rw [h1]
  apply countP_mono
  intro v _ hv
  simp at hv
  exact hsub v hv

@[simp] theorem inAnyComp_append {n : Nat} {G : SimpleGraph n}
    (comps₁ comps₂ : List (CompData G)) (v : Fin n) :
    inAnyComp (comps₁ ++ comps₂) v = (inAnyComp comps₁ v || inAnyComp comps₂ v) := by
  induction comps₁ with
  | nil => simp
  | cons c rest ih => simp [ih, Bool.or_assoc]

theorem CompListValid.append {n : Nat} {G : SimpleGraph n}
    {comps₁ comps₂ : List (CompData G)}
    (hv1 : CompListValid comps₁) (hv2 : CompListValid comps₂)
    (hdisj : ∀ v, inAnyComp comps₁ v = true → inAnyComp comps₂ v = false)
    (hnoEdge : ∀ u v, inAnyComp comps₁ u = true → inAnyComp comps₂ v = true → ¬ G.adj u v) :
    CompListValid (comps₁ ++ comps₂) := by
  induction hv1 with
  | nil => exact hv2
  | @cons c rest hdc hed _ ih =>
    apply CompListValid.cons
    · intro v hcv
      change inAnyComp (rest ++ comps₂) v = false
      rw [inAnyComp_append, Bool.or_eq_false_iff]
      exact ⟨hdc v hcv, hdisj v (by simp [hcv])⟩
    · intro u v hcu huv
      change inAnyComp (rest ++ comps₂) v = true at huv
      rw [inAnyComp_append] at huv
      rcases Bool.or_eq_true _ _ |>.mp huv with hrest | h2
      · exact hed u v hcu hrest
      · exact hnoEdge u v (by simp [hcu]) h2
    · exact ih (fun v hv => hdisj v (by simp [hv]))
        (fun u v hu hv => hnoEdge u v (by simp [hu]) hv)

/-- Combined `le_Fs_of_combine` specialized to configurations where every filled vertex
    outside `comps` is isolated (all its neighbors are holes outside `comps`). -/
theorem le_Fs_of_combine_isolated {n : Nat} {G : SimpleGraph n}
    {H S : Fin n → Bool} (hinit : Reach G (initCfg H) S)
    (comps : List (CompData G))
    (hvalid : CompListValid comps)
    (hmatch : ∀ c ∈ comps, ∀ a : Fin c.m, S (c.emb.toFun a) = !(c.hole a))
    (hiso : ∀ x y, inAnyComp comps x = false → S x = true → G.adj x y →
      S y = false ∧ inAnyComp comps y = false) :
    (List.finRange n).countP (fun v => !inAnyComp comps v && S v) +
      sumNat (comps.map (fun c => card c.target)) ≤ Fs G H := by
  apply le_Fs_of_combine hinit comps hvalid hmatch
  · intro u v hu _ huv ⟨huS, hvS⟩
    have h := (hiso u v hu huS huv).1
    rw [h] at hvS
    exact Bool.noConfusion hvS
  · intro u v hu huS hv huv
    have h := (hiso u v hu huS huv).2
    rw [h] at hv
    exact Bool.noConfusion hv

/-! ## Component Data Constructors and G1 Even-List Pairing Lemma -/

/-- A pair of optimal independent-set targets on component `comp G r c`
    (hole at `c`, and hole at a chosen neighbor `c'` of `c`), bundled for G1 pairing. -/
structure PairedComp {n : Nat} (G : SimpleGraph n) (r c : Fin n) where
  c' : Fin n
  adj_cc' : G.adj c c'
  mem_c' : comp G r c c' = true
  ac : Fin (vertsOf (comp G r c)).length
  ac' : Fin (vertsOf (comp G r c)).length
  ac_eq : (induceEmb G (comp G r c)).toFun ac = c
  ac'_eq : (induceEmb G (comp G r c)).toFun ac' = c'
  target0 : Fin (vertsOf (comp G r c)).length → Bool
  target1 : Fin (vertsOf (comp G r c)).length → Bool
  reach0 : Reach (induceGraph G (comp G r c)) (initCfg (singleton ac)) target0
  indep0 : IsIndep (induceGraph G (comp G r c)) target0
  reach1 : Reach (induceGraph G (comp G r c)) (initCfg (singleton ac')) target1
  indep1 : IsIndep (induceGraph G (comp G r c)) target1
  sum_ge : card target0 + card target1 ≥ alpha (induceGraph G (comp G r c)) + 1

namespace PairedComp

noncomputable def toComp0 {n : Nat} {G : SimpleGraph n} {r c : Fin n} (p : PairedComp G r c) : CompData G where
  m := (vertsOf (comp G r c)).length
  graph := induceGraph G (comp G r c)
  emb := induceEmb G (comp G r c)
  hole := singleton p.ac
  target := p.target0
  reach := p.reach0
  indep := p.indep0

noncomputable def toComp1 {n : Nat} {G : SimpleGraph n} {r c : Fin n} (p : PairedComp G r c) : CompData G where
  m := (vertsOf (comp G r c)).length
  graph := induceGraph G (comp G r c)
  emb := induceEmb G (comp G r c)
  hole := singleton p.ac'
  target := p.target1
  reach := p.reach1
  indep := p.indep1

theorem toComp0_inSet {n : Nat} {G : SimpleGraph n} {r c : Fin n} (p : PairedComp G r c)
    (v : Fin n) : p.toComp0.emb.inSet v = comp G r c v :=
  induceEmb_inSet G (comp G r c) v

theorem toComp1_inSet {n : Nat} {G : SimpleGraph n} {r c : Fin n} (p : PairedComp G r c)
    (v : Fin n) : p.toComp1.emb.inSet v = comp G r c v :=
  induceEmb_inSet G (comp G r c) v

theorem toComp0_card {n : Nat} {G : SimpleGraph n} {r c : Fin n} (p : PairedComp G r c) :
    card p.toComp0.target = card p.target0 := rfl

theorem toComp1_card {n : Nat} {G : SimpleGraph n} {r c : Fin n} (p : PairedComp G r c) :
    card p.toComp1.target = card p.target1 := rfl

end PairedComp

/-- Build `PairedComp G r c` from `(P₂)` on `induceGraph G (comp G r c)`. -/
noncomputable def mkPairedComp {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    {r c : Fin n} (hrc : G.adj r c)
    (hP2 : ∀ a : Fin (vertsOf (comp G r c)).length,
      ∃ a', (induceGraph G (comp G r c)).adj a a' ∧
        Fs1 (induceGraph G (comp G r c)) a + Fs1 (induceGraph G (comp G r c)) a' ≥
          alpha (induceGraph G (comp G r c)) + 1) :
    PairedComp G r c :=
  let C := induceGraph G (comp G r c)
  let e := induceEmb G (comp G r c)
  let hconn := (comp_isTree hT hrc).connected
  let hex_ac := exists_induceEmb_toFun G (comp_self hrc)
  let ac := Classical.choose hex_ac
  have hac : e.toFun ac = c := Classical.choose_spec hex_ac
  let hex_ac' := hP2 ac
  let ac' := Classical.choose hex_ac'
  have hac' : C.adj ac ac' ∧ Fs1 C ac + Fs1 C ac' ≥ alpha C + 1 := Classical.choose_spec hex_ac'
  let c' := e.toFun ac'
  have hc'adj : G.adj c c' := by rw [← hac]; exact e.map_adj.mp hac'.1
  have hc'mem : comp G r c c' = true := induceEmb_toFun_mem G (comp G r c) ac'
  let h0 := exists_reach_indep_of_Fs1 hconn ac
  let t0 := Classical.choose h0
  have ht0 := Classical.choose_spec h0
  let h1 := exists_reach_indep_of_Fs1 hconn ac'
  let t1 := Classical.choose h1
  have ht1 := Classical.choose_spec h1
  { c' := c'
    adj_cc' := hc'adj
    mem_c' := hc'mem
    ac := ac
    ac' := ac'
    ac_eq := hac
    ac'_eq := rfl
    target0 := t0
    target1 := t1
    reach0 := ht0.1
    indep0 := ht0.2.1
    reach1 := ht1.1
    indep1 := ht1.2.1
    sum_ge := by rw [ht0.2.2, ht1.2.2]; exact hac'.2 }

/-- Build a single `CompData G` on `comp G r c` with hole `{c}` using `(P₃)` on `C`. -/
noncomputable def mkCompP3 {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    {r c : Fin n} (hrc : G.adj r c) :
    { d : CompData G //
      (∀ v, d.emb.inSet v = comp G r c v) ∧
      (∀ S : Fin n → Bool, (∀ v, comp G r c v = true → S v = (if v = c then false else true)) →
        ∀ a : Fin d.m, S (d.emb.toFun a) = !(d.hole a)) ∧
      card d.target = Fs1 (induceGraph G (comp G r c))
        (Classical.choose (exists_induceEmb_toFun G (comp_self hrc))) } :=
  let C := induceGraph G (comp G r c)
  let e := induceEmb G (comp G r c)
  let ac := Classical.choose (exists_induceEmb_toFun G (comp_self hrc))
  have hac : e.toFun ac = c := Classical.choose_spec (exists_induceEmb_toFun G (comp_self hrc))
  let h0 := exists_reach_indep_of_Fs1 (comp_isTree hT hrc).connected ac
  let t0 := Classical.choose h0
  have ht0 := Classical.choose_spec h0
  ⟨{ m := (vertsOf (comp G r c)).length
     graph := C
     emb := e
     hole := singleton ac
     target := t0
     reach := ht0.1
     indep := ht0.2.1 },
   ⟨fun v => induceEmb_inSet G (comp G r c) v,
    fun S hS a => by
      have ha_mem : comp G r c (e.toFun a) = true := induceEmb_toFun_mem G (comp G r c) a
      rw [hS _ ha_mem]
      by_cases ha : a = ac
      · rw [ha]; simp [hac]
      · have hne : e.toFun a ≠ c := fun h => ha (e.inj (h.trans hac.symm))
        simp [singleton_ne ha, hne],
    ht0.2.2⟩⟩

/-- Build a single `CompData G` on `comp G r c` with hole `{c'}` where `c'` is given by `e.toFun ac'`. -/
noncomputable def mkCompAt {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    {r c : Fin n} (hrc : G.adj r c) (ac' : Fin (vertsOf (comp G r c)).length) :
    { d : CompData G //
      (∀ v, d.emb.inSet v = comp G r c v) ∧
      (∀ S : Fin n → Bool,
        (∀ v, comp G r c v = true → S v = (if v = (induceEmb G (comp G r c)).toFun ac' then false else true)) →
        ∀ a : Fin d.m, S (d.emb.toFun a) = !(d.hole a)) ∧
      card d.target = Fs1 (induceGraph G (comp G r c)) ac' } :=
  let C := induceGraph G (comp G r c)
  let e := induceEmb G (comp G r c)
  let h0 := exists_reach_indep_of_Fs1 (comp_isTree hT hrc).connected ac'
  let t0 := Classical.choose h0
  have ht0 := Classical.choose_spec h0
  ⟨{ m := (vertsOf (comp G r c)).length
     graph := C
     emb := e
     hole := singleton ac'
     target := t0
     reach := ht0.1
     indep := ht0.2.1 },
   ⟨fun v => induceEmb_inSet G (comp G r c) v,
    fun S hS a => by
      have ha_mem : comp G r c (e.toFun a) = true := induceEmb_toFun_mem G (comp G r c) a
      rw [hS _ ha_mem]
      by_cases ha : a = ac'
      · rw [ha]; simp [e]
      · have hne : e.toFun a ≠ e.toFun ac' := fun h => ha (e.inj h)
        dsimp only [e] at hne
        simp [e, singleton_ne ha, hne],
    ht0.2.2⟩⟩

/-- Build a single `CompData G` on `comp G r c` with two adjacent holes `{c, c'}`. -/
noncomputable def mkCompPair {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    {r c : Fin n} (hrc : G.adj r c) (ac₁ ac₂ : Fin (vertsOf (comp G r c)).length) :
    { d : CompData G //
      (∀ v, d.emb.inSet v = comp G r c v) ∧
      (∀ S : Fin n → Bool,
        (∀ v, comp G r c v = true →
          S v = (if v = (induceEmb G (comp G r c)).toFun ac₁ ∨
                    v = (induceEmb G (comp G r c)).toFun ac₂ then false else true)) →
        ∀ a : Fin d.m, S (d.emb.toFun a) = !(d.hole a)) ∧
      card d.target = Fs2 (induceGraph G (comp G r c)) ac₁ ac₂ } :=
  let C := induceGraph G (comp G r c)
  let e := induceEmb G (comp G r c)
  let h0 := exists_reach_indep_of_Fs2 (comp_isTree hT hrc).connected ac₁ ac₂
  let t0 := Classical.choose h0
  have ht0 := Classical.choose_spec h0
  ⟨{ m := (vertsOf (comp G r c)).length
     graph := C
     emb := e
     hole := pair ac₁ ac₂
     target := t0
     reach := ht0.1
     indep := ht0.2.1 },
   ⟨fun v => induceEmb_inSet G (comp G r c) v,
    fun S hS a => by
      have ha_mem : comp G r c (e.toFun a) = true := induceEmb_toFun_mem G (comp G r c) a
      rw [hS _ ha_mem]
      by_cases h1 : a = ac₁
      · rw [h1]; simp [e]
      · by_cases h2 : a = ac₂
        · rw [h2]; simp [e]
        · have hne1 : e.toFun a ≠ e.toFun ac₁ := fun h => h1 (e.inj h)
          have hne2 : e.toFun a ≠ e.toFun ac₂ := fun h => h2 (e.inj h)
          dsimp only [e] at hne1 hne2
          simp [e, pair_ne h1 h2, hne1, hne2],
    ht0.2.2⟩⟩

/-- Membership in the union of components `comp G r c` for `c ∈ cs`. -/
noncomputable def inComps {n : Nat} (G : SimpleGraph n) (r : Fin n) (cs : List (Fin n)) (v : Fin n) : Bool :=
  cs.any (fun c => comp G r c v)

@[simp] theorem inComps_nil {n : Nat} (G : SimpleGraph n) (r v : Fin n) :
    inComps G r [] v = false := rfl

@[simp] theorem inComps_cons {n : Nat} (G : SimpleGraph n) (r c : Fin n) (cs : List (Fin n))
    (v : Fin n) :
    inComps G r (c :: cs) v = (comp G r c v || inComps G r cs v) := rfl

theorem inComps_r_false {n : Nat} (G : SimpleGraph n) (r : Fin n) (cs : List (Fin n)) :
    inComps G r cs r = false := by
  induction cs with
  | nil => rfl
  | cons c rest ih => simp [comp_r_false, ih]

theorem inComps_iff {n : Nat} (G : SimpleGraph n) (r : Fin n) (cs : List (Fin n)) (v : Fin n) :
    inComps G r cs v = true ↔ ∃ c ∈ cs, comp G r c v = true := by
  simp [inComps, List.any_eq_true]

/-- **G1 Even-List Pairing Lemma (Two-Run Form)**:
    Given an even-length `Nodup` list `cs` of neighbors of `r` with `PairedComp` data,
    and two starting configurations `SA₀, SB₀` (each with `r` empty and full on `cs`),
    produces reachable `S_A, S_B` and `comps_A, comps_B` that leave vertices outside
    `inComps G r cs` untouched and sum to at least `∑_{c ∈ cs} (α(C_c) + 1)`. -/
theorem pairEven_two_runs {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    (r : Fin n) (cs : List (Fin n)) (hnd : cs.Nodup) (heven : cs.length % 2 = 0)
    (hadj : ∀ c ∈ cs, G.adj r c)
    (pcs : ∀ c ∈ cs, PairedComp G r c)
    (SA₀ SB₀ : Fin n → Bool) (hSAr : SA₀ r = false) (hSBr : SB₀ r = false)
    (hSAfull : ∀ c ∈ cs, ∀ v, comp G r c v = true → SA₀ v = true)
    (hSBfull : ∀ c ∈ cs, ∀ v, comp G r c v = true → SB₀ v = true) :
    ∃ (S_A S_B : Fin n → Bool) (comps_A comps_B : List (CompData G)),
      Reach G SA₀ S_A ∧ Reach G SB₀ S_B ∧
      (∀ v, inComps G r cs v = false → S_A v = SA₀ v ∧ S_B v = SB₀ v) ∧
      (∀ v, inAnyComp comps_A v = inComps G r cs v) ∧
      (∀ v, inAnyComp comps_B v = inComps G r cs v) ∧
      CompListValid comps_A ∧ CompListValid comps_B ∧
      (∀ d ∈ comps_A, ∀ a : Fin d.m, S_A (d.emb.toFun a) = !(d.hole a)) ∧
      (∀ d ∈ comps_B, ∀ a : Fin d.m, S_B (d.emb.toFun a) = !(d.hole a)) ∧
      sumNat (comps_A.map (fun d => card d.target)) +
        sumNat (comps_B.map (fun d => card d.target)) ≥
        sumNat (cs.map (fun c => alpha (induceGraph G (comp G r c)) + 1)) := by
  suffices h : ∀ (k : Nat) (cs : List (Fin n)),
      cs.length = 2 * k → cs.Nodup →
      (∀ c ∈ cs, G.adj r c) →
      (∀ c ∈ cs, PairedComp G r c) →
      ∀ (SA₀ SB₀ : Fin n → Bool), SA₀ r = false → SB₀ r = false →
      (∀ c ∈ cs, ∀ v, comp G r c v = true → SA₀ v = true) →
      (∀ c ∈ cs, ∀ v, comp G r c v = true → SB₀ v = true) →
      ∃ (S_A S_B : Fin n → Bool) (comps_A comps_B : List (CompData G)),
        Reach G SA₀ S_A ∧ Reach G SB₀ S_B ∧
        (∀ v, inComps G r cs v = false → S_A v = SA₀ v ∧ S_B v = SB₀ v) ∧
        (∀ v, inAnyComp comps_A v = inComps G r cs v) ∧
        (∀ v, inAnyComp comps_B v = inComps G r cs v) ∧
        CompListValid comps_A ∧ CompListValid comps_B ∧
        (∀ d ∈ comps_A, ∀ a : Fin d.m, S_A (d.emb.toFun a) = !(d.hole a)) ∧
        (∀ d ∈ comps_B, ∀ a : Fin d.m, S_B (d.emb.toFun a) = !(d.hole a)) ∧
        sumNat (comps_A.map (fun d => card d.target)) +
          sumNat (comps_B.map (fun d => card d.target)) ≥
          sumNat (cs.map (fun c => alpha (induceGraph G (comp G r c)) + 1)) by
    exact h (cs.length / 2) cs (by omega) hnd hadj pcs SA₀ SB₀ hSAr hSBr hSAfull hSBfull
  intro k
  induction k with
  | zero =>
    intro cs hlen _ _ _ SA₀ SB₀ _ _ _ _
    cases cs with
    | nil =>
      exact ⟨SA₀, SB₀, [], [], Reach.refl SA₀, Reach.refl SB₀, fun _ _ => ⟨rfl, rfl⟩,
        fun _ => rfl, fun _ => rfl, CompListValid.nil, CompListValid.nil,
        fun _ h => absurd h (List.not_mem_nil), fun _ h => absurd h (List.not_mem_nil),
        by simp⟩
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro cs hlen hnd hadj pcs SA₀ SB₀ hSAr hSBr hSAfull hSBfull
    cases cs with
    | nil => simp at hlen
    | cons c₁ cs' =>
      cases cs' with
      | nil => simp at hlen; omega
      | cons c₂ rest =>
      simp only [List.length_cons] at hlen
      have hlen_rest : rest.length = 2 * k := by omega
      have hnd1 : c₁ ∉ c₂ :: rest := (List.nodup_cons.mp hnd).1
      have hnd2 : c₂ ∉ rest := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
      have hnd_rest : rest.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2
      have hne12 : c₁ ≠ c₂ := fun h => hnd1 (h ▸ List.mem_cons_self)
      have hrc1 : G.adj r c₁ := hadj c₁ List.mem_cons_self
      have hrc2 : G.adj r c₂ := hadj c₂ (List.mem_cons_of_mem _ List.mem_cons_self)
      have hadj_rest : ∀ c ∈ rest, G.adj r c :=
        fun c hc => hadj c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc))
      let p₁ := pcs c₁ List.mem_cons_self
      let p₂ := pcs c₂ (List.mem_cons_of_mem _ List.mem_cons_self)
      have pcs_rest : ∀ c ∈ rest, PairedComp G r c :=
        fun c hc => pcs c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc))
      have hc2_ne_c1' : c₂ ≠ p₁.c' := by
        intro heq
        have hmem1 : comp G r c₁ c₂ = true := heq ▸ p₁.mem_c'
        exact hne12 (comp_unique hT hrc1 hrc2 hmem1 (comp_self hrc2))
      have hc1_ne_c2' : c₁ ≠ p₂.c' := by
        intro heq
        have hmem2 : comp G r c₂ c₁ = true := heq ▸ p₂.mem_c'
        exact hne12 (comp_unique hT hrc1 hrc2 (comp_self hrc1) hmem2)
      have hc1_disj_rest : ∀ v, comp G r c₁ v = true → inComps G r rest v = false := by
        intro v hv
        rw [Bool.eq_false_iff]; intro hin
        obtain ⟨c, hc, hvc⟩ := (inComps_iff G r rest v).mp hin
        have heq := comp_unique hT hrc1 (hadj_rest c hc) hv hvc
        exact hnd1 (List.mem_cons_of_mem _ (heq ▸ hc))
      have hc2_disj_rest : ∀ v, comp G r c₂ v = true → inComps G r rest v = false := by
        intro v hv
        rw [Bool.eq_false_iff]; intro hin
        obtain ⟨c, hc, hvc⟩ := (inComps_iff G r rest v).mp hin
        have heq := comp_unique hT hrc2 (hadj_rest c hc) hv hvc
        exact hnd2 (heq ▸ hc)
      have hc1_disj_c2 : ∀ v, comp G r c₁ v = true → comp G r c₂ v = false := by
        intro v hv
        rw [Bool.eq_false_iff]; intro hv2
        exact hne12 (comp_unique hT hrc1 hrc2 hv hv2)
      -- Run A: G1 on (c₁, p₁.c', c₂)
      let S1A := clearHoles SA₀ [p₁.c', c₂]
      have hreach1A : Reach G SA₀ S1A :=
        gadget_G1 hrc1 p₁.adj_cc' hrc2 hSAr
          (hSAfull c₁ List.mem_cons_self c₁ (comp_self hrc1))
          (hSAfull c₁ List.mem_cons_self p₁.c' p₁.mem_c')
          (hSAfull c₂ (List.mem_cons_of_mem _ List.mem_cons_self) c₂ (comp_self hrc2))
          hne12.symm hc2_ne_c1'
      have hS1A_r : S1A r = false := by
        dsimp only [S1A]
        rw [clearHoles_not_mem _ (by simp [Ne.symm (comp_ne_r p₁.mem_c'), (G.ne_of_adj hrc2)])]
        exact hSAr
      have hS1A_rest : ∀ c ∈ rest, ∀ v, comp G r c v = true → S1A v = true := by
        intro c hc v hv
        have hnin : v ∉ [p₁.c', c₂] := by
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro (rfl | rfl)
          · exact hnd1 (List.mem_cons_of_mem _ ((comp_unique hT hrc1 (hadj_rest c hc) p₁.mem_c' hv) ▸ hc))
          · exact hnd2 ((comp_unique hT hrc2 (hadj_rest c hc) (comp_self hrc2) hv) ▸ hc)
        dsimp only [S1A]; rw [clearHoles_not_mem _ hnin]
        exact hSAfull c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc)) v hv
      -- Run B: G1 on (c₂, p₂.c', c₁)
      let S1B := clearHoles SB₀ [p₂.c', c₁]
      have hreach1B : Reach G SB₀ S1B :=
        gadget_G1 hrc2 p₂.adj_cc' hrc1 hSBr
          (hSBfull c₂ (List.mem_cons_of_mem _ List.mem_cons_self) c₂ (comp_self hrc2))
          (hSBfull c₂ (List.mem_cons_of_mem _ List.mem_cons_self) p₂.c' p₂.mem_c')
          (hSBfull c₁ List.mem_cons_self c₁ (comp_self hrc1))
          hne12 hc1_ne_c2'
      have hS1B_r : S1B r = false := by
        dsimp only [S1B]
        rw [clearHoles_not_mem _ (by simp [Ne.symm (comp_ne_r p₂.mem_c'), (G.ne_of_adj hrc1)])]
        exact hSBr
      have hS1B_rest : ∀ c ∈ rest, ∀ v, comp G r c v = true → S1B v = true := by
        intro c hc v hv
        have hnin : v ∉ [p₂.c', c₁] := by
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro (rfl | rfl)
          · exact hnd2 ((comp_unique hT hrc2 (hadj_rest c hc) p₂.mem_c' hv) ▸ hc)
          · exact hnd1 (List.mem_cons_of_mem _ ((comp_unique hT hrc1 (hadj_rest c hc) (comp_self hrc1) hv) ▸ hc))
        dsimp only [S1B]; rw [clearHoles_not_mem _ hnin]
        exact hSBfull c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc)) v hv
      -- Apply IH to rest with (S1A, S1B)
      obtain ⟨SA, SB, restA, restB, hrRestA, hrRestB, hOutRest, hInRestA, hInRestB,
        hValRestA, hValRestB, hMatchRestA, hMatchRestB, hSumRest⟩ :=
        ih rest hlen_rest hnd_rest hadj_rest pcs_rest S1A S1B hS1A_r hS1B_r hS1A_rest hS1B_rest
      let compsA := p₁.toComp1 :: p₂.toComp0 :: restA
      let compsB := p₁.toComp0 :: p₂.toComp1 :: restB
      refine ⟨SA, SB, compsA, compsB,
        hreach1A.trans hrRestA, hreach1B.trans hrRestB,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · -- outside inComps G r (c₁ :: c₂ :: rest)
        intro v hv
        simp only [inComps_cons, Bool.or_eq_false_iff] at hv
        obtain ⟨hv1, hv2, hvRest⟩ := hv
        have hOut := hOutRest v hvRest
        have hninA : v ∉ [p₁.c', c₂] := by
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro (rfl | rfl)
          · rw [p₁.mem_c'] at hv1; exact Bool.noConfusion hv1
          · rw [comp_self hrc2] at hv2; exact Bool.noConfusion hv2
        have hninB : v ∉ [p₂.c', c₁] := by
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro (rfl | rfl)
          · rw [p₂.mem_c'] at hv2; exact Bool.noConfusion hv2
          · rw [comp_self hrc1] at hv1; exact Bool.noConfusion hv1
        exact ⟨hOut.1.trans (clearHoles_not_mem _ hninA),
               hOut.2.trans (clearHoles_not_mem _ hninB)⟩
      · -- inAnyComp compsA
        intro v
        simp only [compsA, inAnyComp_cons, p₁.toComp1_inSet, p₂.toComp0_inSet,
          hInRestA v, inComps_cons]
      · -- inAnyComp compsB
        intro v
        simp only [compsB, inAnyComp_cons, p₁.toComp0_inSet, p₂.toComp1_inSet,
          hInRestB v, inComps_cons]
      · -- CompListValid compsA
        apply CompListValid.cons
        · intro v hv
          rw [p₁.toComp1_inSet] at hv
          simp only [inAnyComp_cons, p₂.toComp0_inSet, hInRestA v, Bool.or_eq_false_iff]
          exact ⟨hc1_disj_c2 v hv, hc1_disj_rest v hv⟩
        · intro u v hu hv
          rw [p₁.toComp1_inSet] at hu
          simp only [inAnyComp_cons, p₂.toComp0_inSet, hInRestA v, Bool.or_eq_true] at hv
          rcases hv with hv2 | hvRest
          · exact comp_no_edge hT hrc1 hrc2 hne12 hu hv2
          · obtain ⟨c, hc, hvc⟩ := (inComps_iff G r rest v).mp hvRest
            have hne1c : c₁ ≠ c := fun h => hnd1 (List.mem_cons_of_mem _ (h ▸ hc))
            exact comp_no_edge hT hrc1 (hadj_rest c hc) hne1c hu hvc
        · apply CompListValid.cons
          · intro v hv
            rw [p₂.toComp0_inSet] at hv
            rw [hInRestA v]
            exact hc2_disj_rest v hv
          · intro u v hu hv
            rw [p₂.toComp0_inSet] at hu
            rw [hInRestA v] at hv
            obtain ⟨c, hc, hvc⟩ := (inComps_iff G r rest v).mp hv
            have hne2c : c₂ ≠ c := fun h => hnd2 (h ▸ hc)
            exact comp_no_edge hT hrc2 (hadj_rest c hc) hne2c hu hvc
          · exact hValRestA
      · -- CompListValid compsB
        apply CompListValid.cons
        · intro v hv
          rw [p₁.toComp0_inSet] at hv
          simp only [inAnyComp_cons, p₂.toComp1_inSet, hInRestB v, Bool.or_eq_false_iff]
          exact ⟨hc1_disj_c2 v hv, hc1_disj_rest v hv⟩
        · intro u v hu hv
          rw [p₁.toComp0_inSet] at hu
          simp only [inAnyComp_cons, p₂.toComp1_inSet, hInRestB v, Bool.or_eq_true] at hv
          rcases hv with hv2 | hvRest
          · exact comp_no_edge hT hrc1 hrc2 hne12 hu hv2
          · obtain ⟨c, hc, hvc⟩ := (inComps_iff G r rest v).mp hvRest
            have hne1c : c₁ ≠ c := fun h => hnd1 (List.mem_cons_of_mem _ (h ▸ hc))
            exact comp_no_edge hT hrc1 (hadj_rest c hc) hne1c hu hvc
        · apply CompListValid.cons
          · intro v hv
            rw [p₂.toComp1_inSet] at hv
            rw [hInRestB v]
            exact hc2_disj_rest v hv
          · intro u v hu hv
            rw [p₂.toComp1_inSet] at hu
            rw [hInRestB v] at hv
            obtain ⟨c, hc, hvc⟩ := (inComps_iff G r rest v).mp hv
            have hne2c : c₂ ≠ c := fun h => hnd2 (h ▸ hc)
            exact comp_no_edge hT hrc2 (hadj_rest c hc) hne2c hu hvc
          · exact hValRestB
      · -- hMatchA
        intro d hd a
        simp only [compsA, List.mem_cons] at hd
        rcases hd with rfl | rfl | hdRest
        · have hv_mem : comp G r c₁ (p₁.toComp1.emb.toFun a) = true :=
            induceEmb_toFun_mem G (comp G r c₁) a
          have hv_out : inComps G r rest (p₁.toComp1.emb.toFun a) = false :=
            hc1_disj_rest _ hv_mem
          rw [(hOutRest _ hv_out).1]
          dsimp only [S1A]
          by_cases ha : a = p₁.ac'
          · rw [ha]
            have heq : p₁.toComp1.emb.toFun p₁.ac' = p₁.c' := p₁.ac'_eq
            change clearHoles SA₀ [p₁.c', c₂] (p₁.toComp1.emb.toFun p₁.ac') = !(p₁.toComp1.hole p₁.ac')
            rw [heq, clearHoles_mem _ (by simp)]
            simp [PairedComp.toComp1]
          · have hne_c1' : p₁.toComp1.emb.toFun a ≠ p₁.c' :=
              fun h => ha (p₁.toComp1.emb.inj (h.trans p₁.ac'_eq.symm))
            have hne_c2 : p₁.toComp1.emb.toFun a ≠ c₂ := by
              intro h
              have hm2 : comp G r c₂ (p₁.toComp1.emb.toFun a) = true := by rw [h]; exact comp_self hrc2
              exact Bool.noConfusion ((hc1_disj_c2 _ hv_mem).symm.trans hm2)
            rw [clearHoles_not_mem _ (by simp [hne_c1', hne_c2])]
            rw [hSAfull c₁ List.mem_cons_self _ hv_mem]
            have hsing : singleton p₁.ac' a = false := singleton_ne ha
            change true = !(singleton p₁.ac' a)
            rw [hsing]; rfl
        · have hv_mem : comp G r c₂ (p₂.toComp0.emb.toFun a) = true :=
            induceEmb_toFun_mem G (comp G r c₂) a
          have hv_out : inComps G r rest (p₂.toComp0.emb.toFun a) = false :=
            hc2_disj_rest _ hv_mem
          rw [(hOutRest _ hv_out).1]
          dsimp only [S1A]
          by_cases ha : a = p₂.ac
          · rw [ha]
            have heq : p₂.toComp0.emb.toFun p₂.ac = c₂ := p₂.ac_eq
            change clearHoles SA₀ [p₁.c', c₂] (p₂.toComp0.emb.toFun p₂.ac) = !(p₂.toComp0.hole p₂.ac)
            rw [heq, clearHoles_mem _ (by simp)]
            simp [PairedComp.toComp0]
          · have hne_c2 : p₂.toComp0.emb.toFun a ≠ c₂ :=
              fun h => ha (p₂.toComp0.emb.inj (h.trans p₂.ac_eq.symm))
            have hne_c1' : p₂.toComp0.emb.toFun a ≠ p₁.c' := by
              intro h
              have hm1 : comp G r c₁ (p₂.toComp0.emb.toFun a) = true := h ▸ p₁.mem_c'
              exact Bool.noConfusion ((hc1_disj_c2 _ hm1).symm.trans hv_mem)
            rw [clearHoles_not_mem _ (by simp [hne_c1', hne_c2])]
            rw [hSAfull c₂ (List.mem_cons_of_mem _ List.mem_cons_self) _ hv_mem]
            have hsing : singleton p₂.ac a = false := singleton_ne ha
            change true = !(singleton p₂.ac a)
            rw [hsing]; rfl
        · exact hMatchRestA d hdRest a
      · -- hMatchB
        intro d hd a
        simp only [compsB, List.mem_cons] at hd
        rcases hd with rfl | rfl | hdRest
        · have hv_mem : comp G r c₁ (p₁.toComp0.emb.toFun a) = true :=
            induceEmb_toFun_mem G (comp G r c₁) a
          have hv_out : inComps G r rest (p₁.toComp0.emb.toFun a) = false :=
            hc1_disj_rest _ hv_mem
          rw [(hOutRest _ hv_out).2]
          dsimp only [S1B]
          by_cases ha : a = p₁.ac
          · rw [ha]
            have heq : p₁.toComp0.emb.toFun p₁.ac = c₁ := p₁.ac_eq
            change clearHoles SB₀ [p₂.c', c₁] (p₁.toComp0.emb.toFun p₁.ac) = !(p₁.toComp0.hole p₁.ac)
            rw [heq, clearHoles_mem _ (by simp)]
            simp [PairedComp.toComp0]
          · have hne_c1 : p₁.toComp0.emb.toFun a ≠ c₁ :=
              fun h => ha (p₁.toComp0.emb.inj (h.trans p₁.ac_eq.symm))
            have hne_c2' : p₁.toComp0.emb.toFun a ≠ p₂.c' := by
              intro h
              have hm2 : comp G r c₂ (p₁.toComp0.emb.toFun a) = true := h ▸ p₂.mem_c'
              exact Bool.noConfusion ((hc1_disj_c2 _ hv_mem).symm.trans hm2)
            rw [clearHoles_not_mem _ (by simp [hne_c2', hne_c1])]
            rw [hSBfull c₁ List.mem_cons_self _ hv_mem]
            have hsing : singleton p₁.ac a = false := singleton_ne ha
            change true = !(singleton p₁.ac a)
            rw [hsing]; rfl
        · have hv_mem : comp G r c₂ (p₂.toComp1.emb.toFun a) = true :=
            induceEmb_toFun_mem G (comp G r c₂) a
          have hv_out : inComps G r rest (p₂.toComp1.emb.toFun a) = false :=
            hc2_disj_rest _ hv_mem
          rw [(hOutRest _ hv_out).2]
          dsimp only [S1B]
          by_cases ha : a = p₂.ac'
          · rw [ha]
            have heq : p₂.toComp1.emb.toFun p₂.ac' = p₂.c' := p₂.ac'_eq
            change clearHoles SB₀ [p₂.c', c₁] (p₂.toComp1.emb.toFun p₂.ac') = !(p₂.toComp1.hole p₂.ac')
            rw [heq, clearHoles_mem _ (by simp)]
            simp [PairedComp.toComp1]
          · have hne_c2' : p₂.toComp1.emb.toFun a ≠ p₂.c' :=
              fun h => ha (p₂.toComp1.emb.inj (h.trans p₂.ac'_eq.symm))
            have hne_c1 : p₂.toComp1.emb.toFun a ≠ c₁ := by
              intro h
              have hm1 : comp G r c₁ (p₂.toComp1.emb.toFun a) = true := by rw [h]; exact comp_self hrc1
              exact Bool.noConfusion ((hc1_disj_c2 _ hm1).symm.trans hv_mem)
            rw [clearHoles_not_mem _ (by simp [hne_c2', hne_c1])]
            rw [hSBfull c₂ (List.mem_cons_of_mem _ List.mem_cons_self) _ hv_mem]
            have hsing : singleton p₂.ac' a = false := singleton_ne ha
            change true = !(singleton p₂.ac' a)
            rw [hsing]; rfl
        · exact hMatchRestB d hdRest a
      · -- sum bound
        simp only [compsA, compsB, List.map_cons, sumNat_cons,
          PairedComp.toComp0_card, PairedComp.toComp1_card]
        have hp1 := p₁.sum_ge
        have hp2 := p₂.sum_ge
        omega

/-- **G1 Even-List Pairing Lemma (Single Starting Configuration)**:
    Specializes `pairEven_two_runs` to `SA₀ = S` and `SB₀ = S`. -/
theorem pairEven_sum_bound {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    (r : Fin n) (cs : List (Fin n)) (hnd : cs.Nodup) (heven : cs.length % 2 = 0)
    (hadj : ∀ c ∈ cs, G.adj r c)
    (pcs : ∀ c ∈ cs, PairedComp G r c)
    (S : Fin n → Bool) (hSr : S r = false)
    (hSfull : ∀ c ∈ cs, ∀ v, comp G r c v = true → S v = true) :
    ∃ (S_A S_B : Fin n → Bool) (comps_A comps_B : List (CompData G)),
      Reach G S S_A ∧ Reach G S S_B ∧
      (∀ v, inComps G r cs v = false → S_A v = S v ∧ S_B v = S v) ∧
      (∀ v, inAnyComp comps_A v = inComps G r cs v) ∧
      (∀ v, inAnyComp comps_B v = inComps G r cs v) ∧
      CompListValid comps_A ∧ CompListValid comps_B ∧
      (∀ d ∈ comps_A, ∀ a : Fin d.m, S_A (d.emb.toFun a) = !(d.hole a)) ∧
      (∀ d ∈ comps_B, ∀ a : Fin d.m, S_B (d.emb.toFun a) = !(d.hole a)) ∧
      sumNat (comps_A.map (fun d => card d.target)) +
        sumNat (comps_B.map (fun d => card d.target)) ≥
        sumNat (cs.map (fun c => alpha (induceGraph G (comp G r c)) + 1)) :=
  pairEven_two_runs hT r cs hnd heven hadj pcs S S hSr hSr hSfull hSfull

end Problem13
