# Kadam–Dufour–Heubach (2026), Conjecture 2 への反証

## 結果

arXiv:2604.02587v1, Section 8, p. 29 の Conjecture 2 は **偽**である。
`SetNimCounterexample.lean` に、合法手からの完全な Lean 4 証明を収録した。
向き付きの `double` 定理、G5 の P-position、唯一の非零 0-1 不変ベクトル、
2つの zero-reduction sub-game の P-position と不変ベクトル不存在を、いずれも
`sorry`、`native_decide`、カスタム公理なしで証明している。

原典 PDF は <https://arxiv.org/pdf/2604.02587v1> を用いた。入手時の SHA-256 は
`4466e1e2915a3394f0ffef87a9b1e65ff504c58f18cb673d55055bdda7d85251`。
以下の照合はこの v1 に対する自己監査であり、独立査読を意味しない。

## 原典との照合

### Definition 1.1（合法手と通常形）

- `Game n` の `moves : Finset (Finset (Fin n))` は極大移動集合の有限族である。
  `moves_nonempty`、`cover`、`maximal` を構造のフィールドとして保持する。
  原典のグラフは移動集合の包装であり、合法手・勝敗に追加条件を与えないので、
  頂点だけを `Fin n` で表す。
- `Move G p q` は、ある `A ∈ G.moves` があって、変化した全ての山が `A` に属し、
  各山で `q i ≤ p i`、かつ `q ≠ p` であることと定義した。
  したがって原典どおり、`A` の任意の部分集合の山を任意量だけ減らせ、少なくとも
  一山を厳密に減らさなければならない。終局後の「減少」を合法手に含めない。
- `IsP` は合法手による総石数の減少で整礎帰納し、「全ての合法手の行き先が P でない」
  と定義した。`isP_iff_of_candidate` が P-position の特徴付けを与える。
  `not_isP_iff` は非 P から P への合法手の存在を表す。通常形（後手勝ちではなく
  最後に動く方が勝ち）に一致する。

### Doubling construction（一般定理）

`isP_double` は任意の非空 `H : Game m` について、座標 `0` と `m+1` を追加した
`double H` の P-position が

```
p 0 = p (Fin.last (m+1)) ∧ IsP H (oldPart p)
```

に同値であることを証明する。旧ゲームの移動集合 `B` を `B∪{0}` と
`B∪{m+1}` に置き換える。`G5 := double nim3` であり、`G5_moves_exact` は
指定の6集合 `{{0,1},{0,2},{0,3},{1,4},{2,4},{3,4}}` と完全に一致する。

### Definition 3.1（不変ベクトル）

`Invariant` は全ての自然数局面 `p` と、負を含む全ての整数 `c : ℤ` を量化し、
全座標の非負条件 `0 ≤ (p i : ℤ) + c * (z i : ℤ)` を仮定して、

```
IsP G p ↔ IsP G (fun i => ((p i : ℤ) + c * (z i : ℤ)).toNat)
```

とする。したがって正の `c` だけへの弱い同値ではない。
`ZeroOne` は各座標が `0` または `1`、非零は別の仮定として扱う。

### Proposition 3.4

`proposition_3_4_cover_fails` は `p=(0,1,1,1,0)` の非零山 `{1,2,3}` が
どの極大移動集合にも含まれないことを有限判定で証明する。
これは Conjecture 2 の論理的前提ではないが、要求された補足確認である。

### Definition 2.1, 2.2（sub-game と zero reduction）

- `restrict4` / `restrict3` は、指定された残存頂点への逆像による移動集合の制限。
- `rawZero4_exact` により `p_4=0` の制限族は
  `{{0,1},{0,2},{0,3},{1},{2},{3}}`。Definition 1.1 の極大集合だけを
  残す `maximalSets` の結果が `star3.moves`、`zeroReduction4_moves` で確認した。
- `rawZero3_exact` により `p_0=p_4=0` の制限族は
  `{{0},{1},{2}}`。`zeroReduction3_moves` でそのまま3山 Nim に一致する。
- `zeroReduction4_subgame` と `zeroReduction3_subgame` は、原 Definition 2.1 の
  「各元の移動集合の制限がある sub-game の移動集合に含まれる」を別途確認する。

### Definition 2.4（merge reduction）

`MergeReducible` は、少なくとも2頂点の `C` が各移動集合 `A` に対して
`C⊆A` または `C∩A=∅` を満たすこととする。2頂点条件は、実際に山の数が減る
merge reduction を表すためである。`star3_merge_irreducible` と
`nim3_merge_irreducible` はそのような `C` がないことを示す。

### §3.2.1 と Footnote 6

`reduce_z5 p i = p i - min(p 0,p 4) * z5 i` は要求された invariance reduction。
`reduce_z5_cases` は `p_0=0` または `p_4=0` を同値ではなく選言として示す。
`reduce_z5_witness_H1` では `p=(1,0,0,0,0)` の reduction が
`(1,0,0,0,0)`、すなわち H1 の subspace に入り、
`reduce_z5_witness_H0` では `p=(1,0,1,0,1)` が `(0,0,1,0,0)`、
すなわち H0 の subspace に入ることを確認する。

`p_0=0<p_4` では中心が 4 の星になる。これは H1 の左右反転で、同型を除いて同じ
`K_{1,3}` なので、指定された反証に新しい種別は現れない。ファイルが移動集合まで
照合するのは、要求された `p_4=0` の H1 と `p_0=p_4=0` の H0 であり、
この反転同型を別の形式定理にはしていない。Conjecture 2 への反例は、不変ベクトルを
持たない sub-game が少なくとも一つ現れればよいので、これは反証の論理的前提ではない。

`SingleNimStack` は `n=1` と定義した。H1 は4山、H0 は3山なので
`star3_nontrivial` と `nim3_nontrivial` は Footnote 6 の「単一 Nim stack」
除外を満たす。

### Conjecture 2 への適用と Remark 3.3(6)

`z5_ne_zero`、`z5_zeroOne`、`invariant_z5` で G5 は非零 0-1 不変ベクトルを持つ。
`invariant_eq_z5` によってそれは唯一である。一方、
`star3_no_nonzero_invariant` は H1、`nim3_no_nonzero_invariant` は H0 が
非零 0-1 不変ベクトルを持たないことを証明する。どちらの sub-game も非自明、
merge-irreducible で、上記の reduction から実際に生じる。よって Conjecture 2
の全称主張は G5、特に H1 によって反証される。H0 の結果は、Remark 3.3(6) で
用いられる3山 Nim の主張を独立に再証明するものでもある。

## 証明状態（原典照合とは別）

- 主定理：`isP_double`, `isP_G5`, `invariant_z5`, `invariant_eq_z5`,
  `isP_star3`, `star3_no_nonzero_invariant`, `isP_nim3`,
  `nim3_no_nonzero_invariant`, `counterexample_summary`。
- すべての有限 `decide` はカーネル還元可能な判定であり、`native_decide` は使わない。
- `#print axioms` の全出力は
  `[propext, Classical.choice, Quot.sound]`。`sorryAx` とカスタム公理はない。
  これらは Lean/Mathlib の標準的な基礎公理であり、証明の原典適合性を単独で保証
  するものではない。
- 上記の照合はソース v1 の本文に基づくこの作業内の自己監査である。

## 再現コマンド

プロジェクトルートから次を実行する。

```bash
cd research/setnim-conjecture2
./build.sh
```

終了コードは正常時 `0`。`build.log` に `lean --version`、ソースチェック、
ビルド、`#print axioms` の生出力、`EXIT_STATUS` を保存する。
