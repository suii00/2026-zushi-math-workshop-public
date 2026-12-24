# SetNim 予想2の反例候補と検証の記録

**検証後の結論（2026年11月27日）**　[独立検証](AUDIT.md)では、著者の用法に従って非零の不変ベクトルを求める場合、5山の反例が成立すると確認した。1996年の Ehrenborg–Steingrímsson の系6.3から直接導けるため、新規の等級Aには算入しない。この予想への適用の初出は未確認。以下は検証に渡した資料の要約である。

## 1. 原典の問いと答え

- **対象問題**：ずしフェス数学 Workshop **問題01**（Circular Nim (6,2) の必敗局面分類問題）の筆頭原典
- **出典**：Balaji R. Kadam, Matthieu Dufour, Silvia Heubach, *The Invariance Reduction Process — a New Tool to Solve Circular Nim and Related Games*, `arXiv:2604.02587v1`（2026, zbMATH `903002066`, MSC 2020: `91A46`）, **Section 8, p. 29, Conjecture 2** および **Footnote 6**（原典 PDF SHA-256: `4466e1e2915a3394f0ffef87a9b1e65ff504c58f18cb673d55055bdda7d85251`）
- **原典の予想（verbatim）**：
  > **Conjecture 2.** *Let $G$ be a $\textsc{SetNim}$ game that admits invariant vectors. Then every (non-trivial)$^{6}$ sub-game of $G$ that arises through the Invariance Reduction Process also admits invariant vectors.*
  > $^{6}$ *Trivial here means a single $\textsc{Nim}$ stack.*
- **答え**　非零の不変ベクトルを求める場合は **No**。零ベクトルも許すと自明に真となる。[定義と著者の用法](AUDIT.md#原文における不変の意味)

---

## 2. 主結果と証明の要点

### 一般定理（2頂点 Doubling 構成）
任意の空でない SetNim ゲーム $H_0 = \mathrm{SN}(m, \mathcal{B})$（$\mathcal{B} \neq \emptyset$）に新しい2頂点 $x, y$ を追加し、
$$G = \mathrm{double}(H_0) := \mathrm{SN}\bigl(m+2,\; \{B \cup \{x\} \mid B \in \mathcal{B}\} \cup \{B \cup \{y\} \mid B \in \mathcal{B}\}\bigr)$$
と定める。すると通常形の $\mathcal{P}$-position 集合は正確に
$$\mathcal{P}_G = \{(x, y; \bm{p}) \in \mathbb{N}_0^{m+2} \mid x = y \text{ かつ } \bm{p} \in \mathcal{P}_{H_0}\}$$
で与えられる。

- **$\mathcal{P}_G \to \mathcal{P}_G$ が不可能なこと**：どの移動集合も $x$ と $y$ を同時に含まない。$x$（または $y$）を厳密に減らすと $x' \neq y'$ となる。$x, y$ を変えない手は $H_0$ の合法手なので $\bm{p}' \notin \mathcal{P}_{H_0}$ となる。
- **$\mathcal{N}_G \to \mathcal{P}_G$ が存在すること**：
  - $x = y$ かつ $\bm{p} \notin \mathcal{P}_{H_0}$ なら、$H_0$ の勝ち手 $\bm{p} \to \bm{p}' \in \mathcal{P}_{H_0}$（移動集合 $B \in \mathcal{B}$）を $B \cup \{x\}$ 上で $x$ を保ったまま実行すれば $(x,x;\bm{p}') \in \mathcal{P}_G$。
  - $x > y$（$y > x$ も対称）なら、$\bm{p} \in \mathcal{P}_{H_0}$ のときは任意の $B \in \mathcal{B}$ に対し $B \cup \{x\}$ 上で $x \to y$ のみを実行すれば $(y,y;\bm{p}) \in \mathcal{P}_G$；$\bm{p} \notin \mathcal{P}_{H_0}$ のときは $H_0$ の勝ち手（移動集合 $B$）と同時に $B \cup \{x\}$ 上で $x \to y$ を実行すれば $(y,y;\bm{p}') \in \mathcal{P}_G$。

### 最小反例：$G_5 = \mathrm{double}(\mathrm{Nim}_3) = K_{2,3}$ の辺 SetNim
$V = \{0,1,2,3,4\}$、$\mathcal{A} = \{\{0,1\},\{0,2\},\{0,3\},\{1,4\},\{2,4\},\{3,4\}\}$（完全2部グラフ $K_{2,3}$ の辺集合）。

1. **$\mathcal{P}$-position の完全特徴付け**：
   $$\mathcal{P}_{G_5} = \{(p_0,p_1,p_2,p_3,p_4) \in \mathbb{N}_0^5 \mid p_0 = p_4 \text{ かつ } p_1 \oplus p_2 \oplus p_3 = 0\}.$$
2. **唯一の非零 0-1 invariant vector**：$\bm{z}_5 = (1,0,0,0,1)$ は Definition 3.1 の invariant vector であり、かつ非零 0-1 invariant vector として唯一。
3. **Proposition 3.4 の不適用**：$\bm{p} = (0,1,1,1,0) \notin \mathcal{P}_{G_5}$ の非零山 $\{1,2,3\}$ はどの移動集合にも含まれない。
4. **Invariance Reduction Process（§3.2.1）で生じる2つの非自明な sub-game がいずれも invariant vector を持たない**：
   - $\bm{p} \mapsto \tilde{\bm{p}} = \bm{p} - \min(p_0, p_4)\bm{z}_5$ により、以下の2つの零位置 subspace（ともに merge-irreducible かつ単一 Nim 山でない＝Footnote 6 の意味で non-trivial）が生じる：
     - **$Z = \{4\}$**（例：$\bm{p} = (2,1,1,1,1) \notin \mathcal{P}_{G_5} \mapsto (1,1,1,1,0)$）：zero-reduction sub-game は連結な星グラフ $H_1 = \mathrm{SN}(4, \{\{0,1\},\{0,2\},\{0,3\}\}) = K_{1,3}$。$\mathcal{P}_{H_1} = \{(0,a,b,c) \mid a \oplus b \oplus c = 0\}$ であり、非零 0-1 invariant vector を持たない。
     - **$Z = \{0,4\}$**（例：$\bm{p} = (1,1,1,1,1) \notin \mathcal{P}_{G_5} \mapsto (0,1,1,1,0)$）：zero-reduction sub-game は通常の3山 Nim $H_0 = \mathrm{SN}(3, \{\{1\},\{2\},\{3\}\})$。$\mathcal{P}_{H_0} = \{(a,b,c) \mid a \oplus b \oplus c = 0\}$ であり、非零 0-1 invariant vector を持たない（原典 Remark 3.3(6) とも一致）。

### 強化版反例（連結・対称・強制0なしの sub-game）：$G_8 = \mathrm{double}(\mathrm{CN}(6,2))$
$H_0 = \mathrm{CN}(6,2)$ に対する 8山12移動集合の SetNim $G_8 = \mathrm{double}(\mathrm{CN}(6,2))$ では、IRP の $Z=\{6,7\}$ subspace から **$\mathrm{CN}(6,2)$ そのもの**（連結・対称・強制0なし・merge-irreducible・単一 Nim 山でない）が生じ、原典 Remark 3.3(6) により invariant vector を持たない。

---

## 3. 実行場所・使用スキル・検証証拠

| 検証項目 | 実行場所・モデル | 使用スキル | 結果・証拠 |
|---|---|---|---|
| **Lean 4 形式証明・原典照合** | Open Math OS `2026-math-workshop` / `Kimi K3.1 Pro`（Effort: High） | `/skill lean-workflow`<br>（内部で `lean-statement-audit` も併用） | Lean 4.35.0、`EXIT_STATUS=0`、`sorry`/`native_decide`/`admit`/カスタム公理なし。全14主定理の `#print axioms` は `[propext, Classical.choice, Quot.sound]` のみ。<br>ファイル：`SetNimCounterexample.lean`, `build.log`, `os-README.md`, `setnim-conjecture2.zip`（SHA-256: `0ee298110c47c5dc34378e67abe5a9584cd34fcd117bc4e5bbe0dbcf92065df0`） |
| **zbMATH Open 既報調査** | Open Math OS `2026-math-workshop` / `GLM 5.3`（Effort: High） | `/skill zbmath-query` | 検索日 `2026-11-26`。`arXiv:2604.02587`（zbMATH `903002066`）、著者3名（`kadam.balaji-r`, `dufour.matthieu`, `heubach.silvia`）全関連件、`ti:"Invariance Reduction Process"`（1件）、`SetNim`（0件）、`ut:"Simplicial Nim"`（2件）、`ti:"circular nim"`（7件）、`cc:91A46 ti:nim py:2024-2026`（35件）を調べた範囲では、予想2への適用を明記した文献は見つからなかった。 |
| **独立 C++ 全数検算** | ローカル（macOS） | — | `verify_setnim_conj2.cpp`：$G_5$ の $[0..10]^5$ 全 **161,051 局面**で閉形式一致、$\mathrm{CN}(6,2)$ の全 63/63 非零 0-1 ベクトルを具体反例で棄却。 |
| **独立 Python 検算** | ローカル（macOS） | — | `verify_setnim_conj2.py`：$G_5$（16,807 局面）および全 30/30 非不変ベクトル、$H_1$（全 15/15）、$H_0$（全 7/7）、Prop. 3.4 証人、merge-irreducibility、および $G_8 = \mathrm{double}(\mathrm{CN}(6,2))$（6,561 局面）を独立再実装で全数確認。 |

## 4. ローカル再現コマンド

```sh
python3 -B research-round-5/setnim-conjecture2/verify_setnim_conj2.py
clang++ -O3 -std=c++17 research-round-5/setnim-conjecture2/verify_setnim_conj2.cpp -o /tmp/verify_setnim_conj2 && /tmp/verify_setnim_conj2
```

Lean の検証環境と結果は[独立検証の記録](AUDIT.md#macで再現した証拠)を参照。
