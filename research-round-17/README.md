# 第17巡　素数円・Fool’s Solitaire・Global Fibonacci Nim・二進語

2026年12月14日。対象は[ずしフェス数学 Workshop](https://zushi-math-workshop.hora-algebra.chatgpt.site/) の問題10以外。[公開成果](https://zushi-math-workshop.hora-algebra.chatgpt.site/outcomes/) とリポジトリの既存結果を確認し、4問で無限範囲を扱う証明をまとめた。いずれも査読前の研究草稿で、文献上の初出は未確定。各問題の一般予想は残る。

| 問題 | 今回の結果 | 原稿 |
|---|---|---|
| 09 | 十分大きい全長で円の各辺を相異なる高々3個の素数の積にできる。最小素因数にも下限がある | [PDF](../output/pdf/prime-circle.pdf)・[TeX](09-prime-circle/prime-circle.tex) |
| 13 | 一回細分グラフで半分下界を証明。最適値が独立数より1小さいことと元グラフのハミルトン路の同値性を最小次数3以上で証明し、判定の NP 完全性を導く | [PDF](../output/pdf/solitaire.pdf)・[本論](13-solitaire/subdivision.md)・[補論](13-solitaire/complete_bipartite.md) |
| 03 | 同じ大きさの二山を足すと最小勝利手の倍率が両方向に非有界になる最小サイズは6。固定二山が6以下の全28行を分類 | [PDF](../output/pdf/fibonacci.pdf)・[本文](03-global-fibonacci/manuscript.md) |
| 07 | 各文字のラン長列がそれぞれ弱単峰なら、任意ラン数で予想下界を達成または上回る | [証明ノート](07-abelian/unimodal.md) |

## Lean 検証と追加の結果

[Lean 4.36 の証明、検証範囲、再現手順](../lean/round17/README.md)と[主要52定理の依存公理](../lean/round17/audit.log)を追加した。問題03の[補遺 A–D](../output/pdf/fibonacci.pdf#page=10)は、同じ山の勝ち手どうしの間隔、等山6から一山への帰着とその最良の境界、勝ち手がちょうど $m$ 種類となる無限族、第三山の勝ち手の平均個数を扱う。A–C と D の桁の数え上げは Lean で検証し、D の漸近計算は通常の数学的証明で示した。[数値例](03-global-fibonacci/spectrum.log)は直接再帰で別に照合した。

問題13では定理3・系4に加えて初期穴を指定した判定を証明した。問題07では両方の山で構成する平方の同時加算、問題09では合同式と重みの有限部分および余りをまとめる短い類列を検証した。07・09の主定理全体の形式化は残っている。

## 09　素因数の個数を定数にする

[Sun の予想3.16](https://arxiv.org/pdf/1309.1679v9#page=14) の三式 $ab-1,2ab-1,2ab+1$ それぞれに対する結果。円順列は式ごとに選ぶ。$ab-1$ の奇数長で必須の辺 $\{1,3\}$ は値2とし、ほかの全素因数を任意の固定 $0<\varepsilon<1/2$ に対して $n^{1/2-\varepsilon}$ より大きくできる。各値は平方因子を持たない。この種の円の数の対数は $n\log n$ に漸近する。

[従来の構成](../problems/09-sun-prime-circle/notes.md)は排除する素数の積を法として使い、最小素因数について対数規模の下限を得ていた。今回の核心は、各素数で禁じる対応を置換に拡張し、任意の二部分集合に一様な合同式の評価を得る補題2・3である。これによって小さい素数を担当する剰余類と、残りを担当する重み付き篩とをつなぐ。最小次数だけからは一つの円の存在は出ないので、二集合間の辺数下限も証明し、[Favaron–Mago–Ordaz の定理](https://doi.org/10.1016/0012-365X%2893%2990537-4)を適用した。

査読では (2) の一様性と、(4) の上側で法 $pd$ が重複しない条件を特に確認してほしい。線形篩の根拠は Friedlander–Iwaniec, *Opera de Cribro*, Theorem 11.12。Tao の[講義録](https://terrytao.wordpress.com/2015/01/29/254a-supplement-5-the-linear-sieve-and-chens-theorem-optional/)は明示式の参照に限る。同記事の証明については著者が2020年4月5日のコメントで不備を指摘し、上記専門書を案内している。有限体で隣接積をずらした値が原始元となる[別の円順列問題](https://arxiv.org/abs/2612.16111)とは条件が異なる。全辺を素数、または素因数2個以下にする証明は得ていない。

## 13　いつ独立数から1個だけ少なくできるか

[REGS Question 1 と Problem 2](https://dwest.web.illinois.edu/regs/foolsol.html) に対応する部分結果。連結単純グラフ $H$ の全辺を1回ずつ細分して $S(H)$ を作る。$n=|V(H)|\ge2$ なら $F(S(H))\ge\alpha(S(H))-\lfloor n/2\rfloor$。特に元の最小次数が3以上なら $F\ge2\alpha/3$ であり、さらに $F=\alpha-1$ と $H$ にハミルトン路があることが同値となる。その判定は内周10以上の平面二部グラフに制限しても NP 完全。

[従来の系1B](../sprint-p13/proof_2conn_bip_and_delta3.md)はハミルトン閉路による十分条件。[Beeler–Rodriguez 定理2.3](https://msp.org/involve/2012/5-4/involve-v5-n4-p08-p.pdf#page=4)から最小次数3以上のときの上界だけは既知。今回の必要性は、細分点の穴が一つしかないときに、その穴の移動からハミルトン路を復元することで得た。補論では $K_{r,t}$ の細分について厳密値を与え、2連結でも差が線形に増える例を与えた。一般グラフの半分予想は未解決である。

## 03　最小勝利手の非有界な変化

[第12巡の候補03-B・03-C](../research-round-12/candidates-01-05.md) を含む。$F_{14}=377$ からすべての $j\ge14$ で、$(6,6,F_j-8)$ は第三山の全取りだけが勝ち手で、$(6,6,F_j)$ は1個で勝てる。一山の場合は前者が13個または5個、後者が全取りである。初手上限1の必敗集合の自然密度は $5-2\sqrt 5$。固定上限ごとにどの整数基数でも非正則となるが、Zeckendorf 表示なら正則である。

証明は第4節の不等式と第5節の有限検査による。閾値に上限のない欄どうしは不等式で扱う。有限検査そのものが証明の一部で、追加の3万までの直接計算は実装の検算である。[原典 Question 21](https://arxiv.org/pdf/1509.08527#page=12) は任意の二山を対象とし、依然として残る。

## 07　ラン数によらないクラス

[原典 Conjecture 1](https://arxiv.org/pdf/2604.23188#page=1) の下界は、各文字のラン長列がそれぞれ広義増加後に広義減少するなら成立する。二つの山頂の位置は自由である。同じラン長が続く箇所では通常平方の位相を数え、離れた場所で同じ平方が出る場合に重複を補う。証明の第4節では両端の偶奇を点検し、$\delta$ が偶数なら和は常に $\delta$、奇数なら $c-L$ が偶数のとき和が $\delta-1$ となる形で記した。一般の二進語は対象外である。

## 再現方法

リポジトリ直下で Python 3.9 以上の標準ライブラリのみを使用。検算には assert を使うため最適化オプションを外す。

```sh
python3 research-round-17/09-prime-circle/check_congruences.py
python3 research-round-17/13-solitaire/verify.py
python3 research-round-17/13-solitaire/check_complete.py
python3 research-round-17/03-global-fibonacci/verify_tiling.py --compare 30000 --query 6 6 369
python3 research-round-17/03-global-fibonacci/replay_forward.py
python3 research-round-17/03-global-fibonacci/check_spectrum.py
python3 research-round-17/07-abelian/check_unimodal.py
```

- [09の記録](09-prime-circle/verification.log) は13点円、合同式の分解192件、挿入列33,777件。漸近定理は計算に依存しない。
- [13の記録](13-solitaire/verification.log) は証明中の19頂点の道3本、2～6頂点の連結な元グラフ27,475個、乱数2,000例など。[補論の全探索](13-solitaire/complete.log) は13例。
- [03の記録](03-global-fibonacci/verification.log) は40,684欄の証明用検査と840,028個の追加照合。[逆向きの別検証](03-global-fibonacci/forward.log)は順序対49行で71,197欄を検査した。
- [07の記録](07-abelian/verification.log) は短い語30,427件と固定した乱数種による1,250件。中心をまたぐ平方の偶奇の判定も含む。

PDF は Tectonic とヒラギノ明朝・角ゴシックで組版した。ヒラギノがない環境では Noto Serif CJK JP と Noto Sans CJK JP を使う設定であり、改ページ位置が異なる場合がある。

```sh
tectonic -X compile research-round-17/09-prime-circle/prime-circle.tex --outdir output/pdf
tectonic -X compile research-round-17/13-solitaire/solitaire.tex --outdir output/pdf
tectonic -X compile research-round-17/03-global-fibonacci/fibonacci.tex --outdir output/pdf
```
