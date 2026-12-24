# 問題13–16 原典・後続文献の脇の問い一覧（第1・2段）

> 2026年12月25日追記。以下は第11巡時点の調査。13-04〜06 の[減少幅と頻度](../../../review/trees.md)、14 の[極値と先行例](../../../review/labeling.md)、15-00・06・10 の整数座標での否定解の報告と16の二重被覆三角形の進展は[幾何の再評価](../../../review/geometry.md)を参照。

## 読み方・分類・範囲

- **量化**列には、全称/存在・有限/無限・一様性・対象族の制限を書く。「未見」は、本表末に列挙した本文と検索語の照合範囲で未見という意味。新規性を断定しない。
- **分類**は (a) 既知定理に載りそうな弱化・一様性・無限個存在・漸近、(b) 小さい計算で反例が見つかる見込み、(c) 解決済みか既知結果から3行で出る、(d) 本体と同等以上に難しい。混合は `(a:b)` で示す。
- **見込み**の `done` は今回完全な証明/反例を得た項目、`high/mid/low` は未解決候補の順位である。上限5候補に達したので、low の新規探索はしていない。
- 重複して言い換えられた問いは統合し、所在を併記する。本体予想は各問で1項目として含める。
- 「派生」は、原典の文から一段階だけ弱化・族制限した命題であり、原文の問いとは区別する。

## 問題13 Fool's Solitaire

### 本文の文献コード

- **REGS**: West, *Fool's (Peg) Solitaire*, [full text](https://dwest.web.illinois.edu/regs/foolsol.html).
- **BR**: Beeler–Rodriguez, *Fool's Solitaire on Graphs*, Involve 5 (2012) 473–480, [full PDF](https://msp.org/involve/2012/5-4/involve-v5-n4-p08-p.pdf).
- **BW**: Beeler–Walvoort, *Peg Solitaire on Trees with Diameter Four*, AJC 63 (2015) 321–332, [full PDF](https://ajc.maths.uq.edu.au/pdf/63/ajc_v63_p321.pdf).
- **LW**: Loeb–Wise, *Fool's Solitaire on Joins and Cartesian Products of Graphs*, arXiv:1402.7105, [full PDF](https://arxiv.org/pdf/1402.7105).
- **Slides**: Beeler, *Peg Solitaire on Graphs: Current Results and Open Problems* (2013), [full PDF](https://people.mtsu.edu/dongye/wp-content/uploads/sites/7/2025/01/Beeler-compressed.pdf).

| ID | 問題番号・原文引用（15語以内） | 所在 | 量化・現在の解決状況と根拠 | 分類 | 見込み |
|---|---|---|---|---|---|
| 13-00 | BR Conjecture 4.2: “$\alpha(G)-1\le F_s(G)\le\alpha(G)$” | BR p.478 | $\forall G$ 連結。**偽**: BW §4, p.329 が $K_{1,3}(0;2,2,2)$ で $F=5=\alpha-2$ とする。 | c | — |
| 13-01 | REGS Question 1: “Which graphs achieve $F(G)=\alpha(G)$?” | REGS | $F=\alpha$ を満たす全 $G$ の完全分類。JOIN・$G\square K_k$ (LW Thm 2.2, 3.4) 等の族は既知だが一般分類は未見。 | d | low |
| 13-02 | REGS Question 1: “Which graphs satisfy $F(G)<\alpha(G)-1$?” / BW: “Which graphs have ...?” | REGS; BW §5(iii), p.332; BR §4; Slides 22–23 | 完全分類か、追加族の発見かで量化が異なる。直径4木の無限族は既知。「他の族」の存在発見なら扱えるが、全分類は深い。 | d（他族:a） | mid |
| 13-03 | **本体** REGS Problem 2: “Is it true that $F(G)\ge\alpha(G)/2$ for all $G$?” | REGS; BW §5(iv); LW p.2 | $\forall$ 有限単純連結 $G$、初期穴を選択して $\alpha/2$ 以上残せるか。公開文献で未解決。再証明しない既知部分族は WorkShop 記載に限る。 | d | low |
| 13-04 | BR §5(i): “How much can edge deletion lower ...?” / REGS Question 3 | BR pp.478–479; REGS; Slides 22–23 | 削除1辺による $F(G)-F(G-e)$ の最大値/変化量。13-05は任意次数で差1を与えるが、非有界性や上界は NOT YET。 | a | mid |
| 13-05 | BR §5(ii): “If $n$ is large enough, does $ED(n)=0$?” | BR p.479 | 「最終的に消滅するか」という全称・漸近の問い。**REFUTED**: 全 $n\ge5$ で $ED(n)\ge\lfloor(n-3)/2\rfloor$ への反例族を proof.md §1 に証明。 | a | **done** |
| 13-06 | BR §5(ii): “What can be said about $\lim ED(n)/i(n)$?” | BR p.479 | $ED(n)$ の割合の極限。$ED(n)>0$ だけでは極限を決めない。$i(n)$ は同箇所の文では connected と明記していないので分母の解釈も残る。 | a | mid |
| 13-07 | BR §5: “What can be said about $F_s(G\square H)$?” | BR p.479 | 全 $G,H$ で積の情報を求める一般式。LW Thm 3.4, Cor 3.7, Thm 4.1 が部分解決、次の3問に整理される。 | d | low |
| 13-08 | BW §5(i): “What are the conditions for the solvability of trees with diameter five?” | BW p.332 | **通常の** peg solvability の直径5木の条件。独立数の fool’s solitaire の Workshop 既知部分結果とは別問題。全直径5木の完全分類は未確認。 | d | low |
| 13-09 | BW §5(ii): “Can Theorem 3.3 be generalized to describe all graphs?” | BW p.332 | 直径4木の通常 solvability 判定を全グラフへ一般化する問い。範囲が広く、本体級。 | d | low |
| 13-10 | LW Question 1.3: “What is $F(G\square K_2)$ when $G$ is not a bipartite graph having a Hamiltonian path?” | LW p.2 | 二部・Hamilton路を除く全連結 $G$ で正確な値。Cor 3.7 は除外した族だけを決定する。非二部や一般の木への限定が(a)、完全回答は(d)。 | d/a | mid |
| 13-11 | LW Question 1.4: “By how much can $F(G\square H)$ exceed $F(G)F(H)$?” | LW p.2 | 超過の大きさ。**PROVED**: $K_m\square K_m$ で加法 $m-1$・比 $m$ が非有界（LW Thm 3.4の直接の系）。 proof.md §3。 | c | **done** |
| 13-12 | LW Question 1.5: “When does $F(G)F(H)$ exceed $F(G\square H)$?” | LW p.2 | $F(G)F(H)>F(G\square H)$ となる全ての対の分類。$K_{1,3}\square P_3$ と paw の差1例は既知だが一般分類は未見。別因子への無限族は NOT YET。 | d | mid |
| 13-13 | Slides: “Are all chorded odd cycles freely solvable?” | Slides 10 | 全ての頂点数・弦の位置で通常 solvability が自由初期穴で成立するか。特定数の有限検査はあるが一般証明は未確認。 | a:b | mid |
| 13-14 | Slides: “what are the necessary and sufficient conditions ...” | Slides 15 | 全木あるいは直径固定木の通常 solvability 条件。13-08 の一般化。 | d | low |
| 13-15 | Slides: “In particular, what are the values of $S_n/T_n$? Does the sequence have a limit?” | Slides 16 | $n$ 頂点非同一形木に対する通常 solvable な木の割合 $S_n/T_n$ の全項と極限。既知小表は数えるにすぎず、漸近評価が必要。 | a | mid |

取得できていない: Beeler–Gray の該当論文、de Wiljes–Kreh の survey は今回の本文照合対象外の未入手文献とし、内容を推測で補わない（各種タイトル・著者の公開メタデータのみ照合）。未入手のものから新しい問いを捏造していないことを示すため、後方参照は既読の BR/BW/LW/Slides に限定した。

### 問題14 Good edge-labeling

文献コード: **ACGH** = [DAM 2012 full PDF](https://www-sop.inria.fr/members/Frederic.Giroire/publis/2012-DAM-good-edge-labeling.pdf); **BFT** = [arXiv:1109.1125v3](https://arxiv.org/pdf/1109.1125); **M** = [arXiv:1110.2391v1](https://arxiv.org/pdf/1110.2391); **MMP** = [arXiv:1211.2641v1](https://arxiv.org/pdf/1211.2641); **DA** = [arXiv:2408.15181v2](https://arxiv.org/pdf/2408.15181)。増加道は全て **非減少** と定義する。

| ID | 問題番号・原文引用 | 所在 | 量化・現状・根拠 | 分類 | 見込み |
|---|---|---|---|---|---|
| 14-00 | Sereni: “whether every $\{C_3,K_{2,3}\}$-free graph ... is good” | ACGH §1, p.2503 | 全ての $C_3,K_{2,3}$-free graph。**否**: ACGH §3 が無限個のかつ互いに包含でない bad graphs を構成（Prop 3–4）。 | c | — |
| 14-01 | ACGH Problem 31: “polynomial-time algorithm ... treewidth at most $k$” | ACGH §7, p.2512 | $k\ge2$ 固定で GEL が多項式時間か。DA は GEL by treewidth の FPT すら未解決と明記。$c$-GEL の tw+$c$ 版とは異なる。 | a | mid |
| 14-02 | ACGH Problem 32: “polynomial-time algorithm ... a given planar graph” | ACGH §7 | 平面GELの計算量。近年のパラメータ化結果でも完全解消は照合できていない。平面で必ずgoodの場合だけとは別。 | a | mid |
| 14-03 | ACGH Problem 33: “Does there exist a $\{C_3,K_{2,3}\}$-free planar graph which is bad?” | ACGH §7 | 平面・同2障害を除く bad graph の存在（有限/無限個ではなく1個でよい）。未解決、11頂点までの計算は非存在証明ではない。 | b | mid |
| 14-04 | **本体** ACGH Problem 34: “Does every planar graph of girth at least 5 have a good edge-labelling?” | ACGH §7 | 全平面 girth≥5 グラフ。girth≥6 は Cor 18 で肯定、平面を外すと M Cor 4 で任意girthのbad例。 | d | low |
| 14-05 | ACGH Conjecture 35 / BFT 1.1: “no critical graph with average degree less than 3, with the exception ...” | ACGH §7; BFT §1 | 全critical graphの少数例外分類。**偽（元の2例外版）**: BFT Figure 1 の9頂点13辺、girth 4、平均次数26/9のcritical graph。girth≥5 は BFT Thm 1.2 で真。 | c | — |
| 14-06 | ACGH Conjecture 36: “For any $c<4$ ... finite list ...” | ACGH §7 | 各 $c<4$ について平均次数≤c のcritical graphが有限個か。これを弱めた BFT 7.1 も未解決。平均次数4で無限個の critical $J_{2,2,k}$ があるため定数4は境界。 | a | high |
| 14-07 | ACGH Problem 37: “What is the maximum number $g(n)$ of edges ...?” | ACGH §7; MMP §3 | 全 $n$ の exact function。MMP Thm 1 により $g(n)=(n/2)\log_2 n-O(n)$、2の冪で leading term tight。**漸近一次項は解決**、二次項は NOT YET。 | c（二次:a） | high |
| 14-R1b | REGS Problem 1: “minimum number of edges in a bad graph” | West REGS, Problem 1 second sentence | 各 $n$ で、特に $C_3,K_{2,3}$ を避けるbad graphの最少辺数と極値族。ACGH Theorem 30 はlower boundを与えるが、それに一致する構成や exact family は未解決。BFT Fig 1の9頂点13辺例は上の一例にすぎない。**欠ける補題**: 極小密度のcritical下限に一致する無限構成。 | a:b | high |
| 14-D∞ | **派生・無限個の $n$ 版**: 14-07 で全 $n$ の決定を無限個の $n$ への決定に変更 | ACGH Problem 37 から一段階の弱化 | $g(2^k)=k2^{k-1}$（$k\ge0$）と完全に決定。MMP Thm 1 の上界と ACGH Lemma 11 による超立方体の matching-cut 帰納ラベルで一致。全 $n$・二次項は NOT YET、即答のため(c)。 | c | **done** |
| 14-08 | BFT footnote 1: “a finite number $g$” | BFT p.3 | 全部のグラフに一様なgirth閾値があるか。**否**: M Cor 4 が各 $g\ge3$ に bad graph。最大次数付きは M Thm 5 で肯定。 | c | — |
| 14-09 | BFT Conjecture 7.1: “For every $c<4$ ... with girth at least five ... is finite” | BFT §7, p.22 | 高girth版。BFT自ら c=3 は解決と書くが、定理の「<3」と「≤3」の差を無視しない。3<c<4 は未解決で、放電条件 $\sum(6-2d(v))>0$ が破れる。 | a | high |
| 14-10 | BFT Conjecture 7.2: “no critical graph with average degree less than 3” | BFT §7 | 例外を $C_3,K_{2,3}$, Figure 1 の3つだけとする分類。上記BFT反例とは別の修正版。13個の B-operation と11頂点の限定探索は失敗。 | a:b | high |
| 14-11 | MMP §3: “Perhaps ... in fact $f(n)=b(n)$?” | MMP pp.9–10 | 全 $n$ で MMP 構成の辺数が最適か。**REFUTED**: 10頂点16辺good graphがあり $f(10)=16>b(10)=15$。$10\cdot2^k$ で差 $2^k$ も証明。 | b | **done** |
| 14-12 | MMP §3: “investigate the second order term of $f(n)$” / “improving the dependence on $\Delta$” | MMP §3 | (i) $f(n)-n\log_2n/2$ の漸近精密化は未解決、上の無限族は下からの補正だけ。(ii) $40\Delta$ のgirth条件については、M Thm 5 から任意 $c>e$ で $2c\Delta$（大きい $\Delta$）が直接出るが、最適依存・小 $\Delta$ は NOT YET。 | a | high/mid |
| 14-13 | DA Question 1: “if $G$ is good then $G$ is $f(tw)$-good” | DA §Further research, p.4 | 全good graphで、必要ラベル数を treewidth だけの関数に制御できるか。肯定ならDA Thm 6.1経由で treewidth FPT。 | a | high |
| 14-14 | DA Question 2: “if $G$ is good then $G$ is $f(\Delta)$-good” | DA p.4 | 最大次数だけによるラベル数上界。著者らは恒等 $f(\Delta)=\Delta$ を予想。有限例での恒等反例は未発見。 | a:b | high |
| 14-15 | DA Question 3: “FPT parameterized by ... paths with at most four vertices?” | DA p.4 | GEL/$c$-GEL のmodulator-to-small-pathsパラメータ化。Q1/Q2 の肯定ならDA Thm 6.1/6.10に帰着。 | a | mid |
| 14-16 | DA Further research: “GEL is FPT parameterized by feedback vertex set or by treewidth ... even XP” | DA p.4 | treewidth または feedback vertex set での GEL のFPT/XP。$c$-GEL や tw+$\Delta$ の結果では解けない。 | a | mid |
| 14-17 | DA Further research: “whether it can be generalized to $c$-GEL” | DA p.4 | (i) star-forest-modulator上のFPT手法を $c$-GEL に拡張、(ii) “whether GEL admits a polynomial kernel parameterized by sfm” という別の未解決注記（各引用は独立短文化）。tw+$c$, tw+$\Delta$ は unlikely as polynomial kernels と注記。 | a | mid |

### 問題15 平衡直線

文献コード: **Green** = [100 Open Problems, Problem 75](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=36); **Pinchasi** = [DOI PDF](https://link.springer.com/content/pdf/10.1007/s00454-003-2826-8.pdf); **PP** = [DOI](https://doi.org/10.1007/s00454-001-0013-3); **CL** = [arXiv:2308.02466](https://arxiv.org/pdf/2308.02466); **SMQH** = [arXiv:2506.00224](https://arxiv.org/pdf/2506.00224)。$D(X)$ を決定直線の imbalance の最小、$\mu(n)=\max_{|X|=n}D(X)$ とする。

| ID | 問題番号・原文引用 | 所在 | 量化・現状・根拠 | 分類 | 見込み |
|---|---|---|---|---|---|
| 15-00 | **本体** Green Problem 75: “differ by at most 100?” | Green p.36 | $\forall X\subset\mathbb R^2$（有限、少なくとも2点）に決定直線で imbalance≤100 が存在するか。**未解決**、Pinchasi定理が $C\log\log n$、差2版は偽。123点の著者発表は未入手。 | d | low |
| 15-01 | Pinchasi: “Are there any good upper bounds for $\mu(n)$?” / “is it possible that $\mu(n)\le1$ for every $n$?” | Pinchasi §1, p.416 | 全点集合の一様上界と「≤1か」。後者は同頁のAlon 12点例で偽。前者は Thm 1.2 で $O(\log\log n)$。 | c | — |
| 15-02 | **派生**: 15-00 の100を $C\log n,C\sqrt n,o(n)$ に変更 | Pinchasi Thm 1.2 から一段階の弱化 | 全て **PROVED**: $\log\log n$ がそれらより小さいため、Pinchasi定理を量化だけ変えて使う。新しい上界改良ではない。 | c | **done** |
| 15-03 | **派生（一般位置版）**: 本体を no-three-collinear に制限 | Pinchasi §1 が一般位置に言及 | 全一般位置点集合の $D(X)$。**完全に分類**: 偶数 $n$ は0、奇数 $n$ は1（proof.md §5、向き付き回転スイープ）。 | c | **done** |
| 15-04 | **派生（凸位置版）**: cmd 15-03 を更に厳密凸位置に制限 | 15-03 から一段階 | $p_0p_{\lfloor n/2\rfloor}$ で偶数0・奇数1。15-03の特例だが、対角線だけで証明できる。 | c | **done** |
| 15-05 | **派生（格子点・≤1版）**: 15-01 の $X$ を $\mathbb Z^2$ に制限 | 15-01 または SMQH §6.3 から一段階 | **偽**: SMQH Table 3 の21点を $T(x,y)=5720(x/\sqrt3,y)$ で整数点に変換。minimbalance=2。既存21点の特殊化で新配置ではない。 | c | **done** |
| 15-06 | **派生（格子点・100版）**: 本体を $X\subset\mathbb Z^2$ に制限 | 15-00 から一段階 | 未解決として照合範囲では見つかっていない。Pinchasiの上界と15-05の下界2が残り、格子固有の短い補題なし。 | a | mid |
| 15-07 | PP / Baloglou: “at least $n$ balanced lines” | PP Thm 1.3, p.611 | $n$ 黒・$n$ 白、一般位置で、各側の黒数=白数となる決定直線が少なくとも $n$。**PROVED**（同論文）。一般位置の平衡線評価に利用可能、単色近似でない。 | c | — |
| 15-08 | Pinchasi Conjecture 7.1: “$f(k,k)\le2k+C$” | Pinchasi §7, p.435 | 各側少なくとも $k$ 点を持つ線がない非共線集合の最大点数が線形+絶対定数。両側の開半平面に下限を課すと差だけでなく直線上の点数も制限する。本体との同値性は未確認。第11巡の照合では Thm 1.2 の $2k+O(\log\log k)$。 | d | low |
| 15-09 | Pinchasi §7, Eq. (8): “$f(k,l)=O(\log(|k-l|+\log(k+l)))$” | Pinchasi §7 | 非対称版の remark、新規の問いではないが方法の射程を区別するため記録。小 $l$ では Kupitz–Perles により漸近最適と述べる。 | c | — |
| 15-10 | CL Conjecture 5.1: “There exists an unbounded function $f:\mathbb N\to\mathbb N$” | CL §5, p.27 | 各 $n$ に普通直線の点集合で全決定直線の imbalance が $f(n)$ 以上という下界無限族。$c\log\log n$ を提案、本体を否定的に解く側。 | d | low |
| 15-11 | CL Theorem 1.2: “each pseudoline differ by at least $c\log\log n$” | CL p.3 | **Pseudoline generalized configuration** については証明済み。通常の直線の下界には流用不可。 | c | — |
| 15-12 | SMQH §6.3: “What is the smallest even (odd) number ... imbalance of 2?” | SMQH p.13 | 最小偶数/奇数点をそれぞれ12/21と SAT + realizability で回答。計算論文の既報結果なので新規証明としては再実施しない。 | c | — |
| 15-13 | SMQH §7: “our future research will focus on finding a 3-EU set” | SMQH p.14 | $\exists X$ で $\Delta(\ell)\ge3$ が全決定線成立。同論文・CL当時は未解決。User指定の123点著者発表があるが、原発表は未入手で検証せず。 | c（未入手の現状付） | — |

| 15-14 | CL §5: “we can take $f(n)=c\log\log n$” / “whether there are configurations like ours which can be realised by lines” | CL p.27 | (i) 15-10を通常直線 $c\log\log n$ まで精密化できるか、(ii) Conlon–Lim型 generalised configuration を通常直線で実現できるか。Pseudoline定理は解決済みだが、どちらも別量化で未解決。 | d | low |
| 15-15 | CL §5: “every finite point set has a plane through at least three” | CL p.27 | $\mathbb R^3$ に一様 $k$ で、少なくとも3点を含む平衡平面を求める問題。単純な射影による $O(\log\log n)$ より改善するかは NOT YET。 | d | low |
| 15-16 | CL §5: “the plane only pass through at least two points” | CL p.27 | $\mathbb R^3$・少なくとも2点を含む同一様問題。**DERIVED-GP (no four coplanar) を解決**: 任意の指定 $p,q$ を通り imbalance≤1 の平面がある（回転事象列を使用）。同時共面衝突を扱う無制限版は NOT YET。 | a（無制限:d） | **done**(限定) |
| 15-17 | PP remark after Claim 1.5: “also true for all points” | PP p.612，Figure 1 p.613 | 一般位置かつ任意の内点 $v$ に、$v$ を通る weighted balanced line があるか。**否**（原論文附図）。今回も $v_2=(1,1)$ の内点で全3候補線を陽に計算して再現。 | c | **done**(再現) |
| 15-18 | PP §8: “determine no balanced line” | PP p.626 | General position を外した weighted balanced line existence は既に否。正負3点ずつ・3組の共線点を含む6点例を明示し、全6種類の bichromatic line の左右 weight sum を直接計算して再現。 | c | **done**(再現) |
| 15-19 | Kalai: “What is the maximum number of times” | Kalai blog penultimate paragraph（reduced word） | 逆向き順列の reduced word に特定の generator $(i,i+1)$ が現れる最大回数。Gaetz–Gao–Jiradilok–Nenashev–Postnikov, arXiv:2204.03033, Thm 1.1/1.2 により固定 $k$ で $\mathcal M(k,n)=c_kn+p_k(n)$（周期 $p_k$）。全 $k$ の決定は k-set 相当。 | (a,d) | high |
| 15-20 | Kupitz–Martini–Perles: “having no k-bisector (this might be best possible)” | Abstract, *k-Bisectors of Finite Planar Sets*, journal p.981 | $2k+4$ 点の構成が最適かもしれない弱い wording。**FULL TEXT UNOBTAINED** のため、全 $k$ で $f(k,k)=2k+4$ の正式予想とは断定しない。 | d | low |
| 15-21 | Kupitz: “what is the minimal number $n$, ensuring that any spanning set” | *Separation...*, Theorem 2.1, abstract, Combinatorica 13 (1993) | $\mathbb R^3$ で両開半空間に1000点ずつ必要な場合の最小点数。**$n=4001$**（abstract確認）。FULL TEXT UNOBTAINED なので、その一般化を推測しない。 | c（abstract） | — |

未入手: Kupitz の1979年 Aarhus lecture notes、Alon の personal communication 原資料、上記123点の著者発表の一次リンク、Kupitz–Martini–Perles 2017 と Kupitz 1993 の全文。未入手の原典の中身は推測で書かず、取得した abstract または Pinchasi/Green/CL の公開本文による二次記述だけを照合した。


### 問題16 立方体・正四面体と共通展開 / refolding

文献コード: **DO** = Demaine–O’Rourke, *Geometric Folding Algorithms* (2007); **SHU** = [Shirakawa–Horiyama–Uehara 2015](https://origami.jp/osmejpapers/v004-n001-Shirawaka.pdf); **DD** = [Demaine et al., *Any Platonic Solid...*](https://erikdemaine.org/papers/Refolding_CGTA/paper.pdf); **ADKU** = [CCCG 2022](https://www.torontomu.ca/content/dam/canadian-conference-computational-geometry-2022/papers/CCCG2022_paper_12.pdf); **C** = [Chung et al. 2025](https://www.jstage.jst.go.jp/article/ipsjjip/33/0/33_981/_pdf/-char/en); **HU** = [Horiyama–Uehara 2010](https://ipsj.ixsq.nii.ac.jp/record/71018/files/IPSJ-AL10132001.pdf)。以降のRR/OZ/OUは本問題の直接関連文献の本文である。

**モデル注意.** DO は原則として nonoverlap、DD/C は overlap を許す。ADKU は単純多角形を扱う。DD は凸 intermediate、C の汎用2段階法は一般に非凸 intermediate。これらを混ぜない。

| ID | 問題番号・原文引用（15語以内） | 所在 | 量化・現状・根拠 | 分類 | 見込み |
|---|---|---|---|---|---|
| 16-00 | **本体** DO Open Problem 25.6 / C: “1-step refolding from a cube to a regular tetrahedron?” | DO p.424; C §1 p.982 | 等面積にした cube と regular tetrahedron に共通展開があるか。C が still-open と明記。重なり許容モデルでも未解決。 | d | low |
| 16-01 | DO: “Is the space always connected” | DO §25.8.2, p.420 | 全凸多角形で folding space が連結か。**否**: Figure 25.48 系に $\Theta(n^2)$ の孤立形状。 | c | — |
| 16-02 | DO: “Are there at most a constant number of rings” | DO §25.8.2 | 頂点数に独立に環数を定数で抑えられるか。**否**: 同族に $\Theta(n)$ rings。 | c | — |
| 16-03 | DO: “all these gluings lead to distinct polyhedra” | DO §25.8.2, p.422 | 提示系の gluing が全て相異なる立体を与えるか（almost certain としつつ証明困難）。一般論ではなくその族の injective 性が未解決。 | d | low |
| 16-04 | DO Open Problem 25.5: “Characterize those polygons that have a flat folding” | DO p.423 | 全ての多角形 $P$ に対し、flat/doubly covered folding が存在するかの判定・分類。指定された Alexandrov gluing を $O(n^3)$ 判定する別問題は既知。 | d | low |
| 16-05 | DO: “which convex polygons $P$ can wrap which convex polygons $Q$” | DO §25.8.3, p.423 | $P,Q$ の wrapping relation。**解決**: 片方を固定した可能リストは多項式時間計算可能と書中で説明。 | c | — |
| 16-06 | DO: “Is there a polygon that folds to two incongruent orthogonal boxes?” | DO p.424 | 1枚から二つの非合同な直交箱に折れる例。**Yes**、Figure 25.53。 | c | — |
| 16-07 | SHU Conjecture 1: “任意の $\varepsilon$ に対して，立方体と誤差 $\varepsilon$ のほぼ正4面体の共通の展開図が存在する” | SHU p.52 | $\forall\varepsilon>0$ への近似の一様存在。Theorem 5 は一つの極小誤差の構成だけ。Uehara (2020) 未入手なので、後続の全 $\varepsilon$ 証明の有無は未確認。**欠ける補題**: 波の定式化と単純連結性。 | a | high |
| 16-08 | SHU Observation 1 + remark: “正確な「波状線」の特徴づけやその証明” | SHU p.51 | 連分数の係数から wave 境界を正確に特徴づける問い。原文も定義と証明不足を認識。16-07の制御補題。 | a | high |
| 16-09 | SHU: “we obtain the common unfolding in the limit” | SHU English abstract, p.45; §4 | 正四面体パラメータへの無限点集合の収束と、その極限が合法な展開か。位相がまだ不明確で、有限多角形の本体は別。 | d | low |
| 16-10 | SHU conclusion: 他の正多面体との類似構成 | SHU p.52 | cube/regular-tetrahedron 法を他の Platonic solid へ移すか。tetramonohedral p2 characterization が使えないため一律ではない。 | d | low |
| 16-11 | DD §7: “Finding a shorter refolding sequence than Theorem 5” | DD p.15 | dodecahedron→tetramonohedron の4 stepを1–3にするか。Cの非凸2-stepで凸 intermediate への改善にはならない。 | a | high |
| 16-12 | DD §7: “What pairs of convex polyhedra are connected ...?” / C §6 | DD p.15; C p.987 | 全等面積凸 $P,Q$ に凸 intermediate の有限列があるか。C Cor 3.2 は非凸を許す別モデルで未解決。 | d | low |
| 16-13 | DD §7: “Is the regular dodecahedron refoldable to a tetramonohedron?” | DD p.16 | DDの“refoldable”は1-step、dodecahedron と tetramonohedron の共通展開の存在。Theorem 5 は4 steps なので別。 | d | low |
| 16-14 | DD §7: “Are all Archimedean and Johnson solids refoldable to tetramonohedra?” | DD p.16 | 各 Archimedean/Johnson solid について共通展開があるか。有限族でも展開の構成が必要。 | d | low |
| 16-15 | DD §7: “Is there any convex polyhedron not refoldable to a tetramonohedron?” | DD p.16 | tetramonohedron と共通展開できない凸 $P$ があるか。全て否なら一般3-step経路に直結。 | d | low |
| 16-16 | DD §7: “all such common unfoldings overlap?” | DD p.16 | 共通展開があるが非重なり版が常に不可能な2立体があるか。単純/重なりモデルの等価性の問い。**NOT YET**, 1つのpairで証明すればよい。 | b | high |
| 16-17 | ADKU §1 / C §6: “a pair of polyhedra having no common unfolding” / “Are there examples where 1-step refolding is impossible?” | ADKU p.9; C p.987 | 少なくとも1ペアへの 1-step 不存在。**未解決**。ADKU の $n<300$ は特殊族の有限排除で、無制限の答えではない。 | d/b | low |
| 16-18 | ADKU §5: “This condition seems not to be satisfied by any sequence” | ADKU p.15（closure $(*)$、§3.3） | 全Algorithm-1候補系列で $(*)$ が偽と証明し、代数的独立DCTでの頂点制限を外す問題。ADKU Lemma 13/15 が鍵。 | d | low |
| 16-19 | ADKU §5: “extension to polyhedra with more than three vertices” | ADKU p.15 | 頂点数3以上の立体にも離散化法を拡張するか。cut-tree topology と角制約を追加する必要があり、インスタンス自体は一般化研究課題。 | d | low |
| 16-20 | C §1: “Is the resulting graph $G_A$ connected?” | C p.981 | 等面積の全 polyhedral manifold 対について連結か。**肯定**: Thm 3.1/Cor 3.2、2 steps。 | c | — |
| 16-21 | C §1: “We conjecture that two steps is also optimal” | C p.982 | 1-stepが存在しない等面積凸ペアがあるか（2の上界は全対で成立）。理論的には少なくとも1例で十分。16-17と同方向。 | d | low |
| 16-22 | C §5: “whether this can be accomplished by leaf reparenting operations” | C p.987 | spanning-tree の葉つき交換で全ての全域木を遷移できるか。**固定隣接グラフ版は否**: proof.md §4 の6頂点不変量。進化的幾何隣接グラフ版は NOT YET。 | c（幾何:a） | **done**(固定) |
| 16-23 | C §6: “If the two given polyhedra are convex, is there a finite-step ...?” | C p.987 | 全等面積凸の間で中間も凸に保つ有限 refolding。16-12と同じで合体しないよう出典併記。 | d | low |
| 16-24 | C §6: “avoid self-intersection without assuming slit-freeness” | C p.987 | slit-freeでない tree-shaped n-cubes でも自己交差なしで refold できるか。Abel+2024は別のスライドモデルで保証、nonleaf操作が未解決。 | a | high |
| 16-25 | C §6: “support non-tree-shaped polycubes of the same surface area?” | C p.987 | tree dual を仮定しない指定 polycube への拡張。現行 theorem は面積 $4n+2$ のtree-shapedのみ。 | a | mid |
| 16-26 | C §6: “Can we improve the number of refolding steps ...?” | C p.987 | doubly covered $n$-gon の $O(n)$、tree-shaped $n$-cubes の $O(n^2)$ の改善または下界。同じ2-step一般結果は中間族の制約を守らない。 | a | high |
| 16-27 | C §5: “It remains open whether we can get similarly good bounds” | C p.987（parallel model） | parallel cube-sliding/leaf-focused refoldingの丸数を modular-robotics に近づけるか。「similarly good」は文脈で定量化が要る研究案。 | a | mid |
| 16-28 | HU Theorem 2: “There exists no polygon $P$ such that” | HU pp.1–4 | 正四面体の任意展開と他の Platonic solid の **edge-cut**展開の一致を排除（既知）。2辺の同一crease だけを意味しない。cubeを含む。 | c | — |
| 16-29 | **派生（凸単純多角形 DCT 版）**: ADKU 16-17/16-18 をconvex polygonに制限 | ADKUから一段階特化 | 撤回前の証明が想定した標準六角形についても、ADKU Lemma 13 の偶数block・全周の処理と、spreading sequenceの長さ1の端点整理が未完了。したがって原命題の反例でもなく、NOT YET。 | a | mid（撤回） |
| 16-30 | **派生（凸 cube版）**: 本体をconvex polygonに制限 | 本体から一段階特化 | cube単独で凸展開がないことは Demaine–Demaine–Lubiw–O’Rourke Thm 4.2/Cor 4.3 で既知。 | c | — |

#### 関連する refold-rigidity・zipper 文献の明記された問い

以下は原質問16を解く方向とは直接関係しないが、照合した主要文献に明記された問いと区別目として記録する。

| ID | 原文引用と所在 | 量化・現状 | 分類 | 見込み |
|---|---|---|---|---|
| 16-31 | Refold Rigidity §6: “almost every star unfolding ... refold-rigid?” | 一般/ほとんど全ての星型展開でのgeneric refold rigidity。“almost”の測度も未明示。 | a（未形式化） | low |
| 16-32 | Refold Rigidity §6: “Almost all polyhedra are edge-unfold transformers.” / “edge-unfold rigid” | どちらのgeneric classが支配的か。測度未指定。 | a | low |
| 16-33 | Refold Rigidity §6: “Characterize the polygons $P$ that can fold in two different ways” | 同一多角形に**同一** polyhedronの異なるAlexandrov gluingがある条件。二つの異なるpolyhedraへ折る話題ではない。 | d | low |
| 16-34 | Refold Rigidity §6: “the unfoldings are required to avoid overlap?” | transformer結果をnonoverlap展開に拡張できるか。16-16に近いモデル差。 | a:b | high |
| 16-35 | Refold Rigidity §6: “What is the connected component structure of this space?” | 凸 polyhedra のedge-unfold/refolding グラフの全構造。 | d | low |
| 16-36 | Refold Rigidity §6: “the set of all polyhedra that can be formed” | 一つの $P$ から到達可能な全 $Q$ の記述。集合が>1だけとは別。 | d | low |
| 16-37 | Refold Rigidity §6: cube の11 edge-unfoldings のうちの最大体積 | 有限個のrefoldingの最大体積と cube 自身の最適性。計算表だけでは今回の成果としない。 | b | mid |
| 16-38 | O’Rourke *Flat Zipper-Unfolding Pairs*: “Does each of the Platonic solids form a zipper pair” | 全五つの existence。**解決**: dodecahedron は全Hamiltonian展開がzip-rigid、他4つは構成あり（同論文§2.5）。 | c | — |
| 16-39 | 同上: “which polyhedra are net pairs, or more specifically, zipper pairs” | 一般的な構造・分類。特定族の構成/否証はあっても全体は NOT YET。 | d | low |
| 16-40 | 同上: “determine the exact number of geometrically distinct Hamiltonian paths” | 正二十面体の **geometric orbits** の正確な数。ラベル付き512/608/720とは別量化。 | b | mid |
| 16-41 | 同上 footnote 4: “a combinatorial explanation” | 固定二十面体辺を通る labelled Hamiltonian cycles が $2^9=512$ となる構造的理由。 | b:c | mid |
| 16-42 | O’Rourke *Common Edge-Unzippings for Tetrahedra*: “I conjecture that all the zipper-paths in Proposition 1” | 厳密凸の等辺多角形の構成で、全てのzipper pathがAlexandrov多面体の辺に沿うか。 | a | mid |

アクセス: DO の書籍本文は Ultramath メンバーが公開ミラーで読了。Uehara (2020)、Refold Rigidity の2013年最終版は未入手（2012 extended version を使用）。どの場合も未入手部分を推測していない。

### 最終ランキングと攻略上限

1. **done / a**: 13-05 → $ED(n)$ の線形下界。原文の量化をそのまま反証。
2. **done / b**: 14-11 → $n=10$ の明示反例と $10\cdot2^k$ の無限族。
3. **done / c**: 13-11 → 加法・倍率の超過とも非有界。
4. **done（限定派生）**: 16-22 → 6頂点/6個立方体の道不変量（ただし固定グラフの範囲）。
5. **done（限定派生）**: 15-03 → 一般位置の偶奇完全分類。
6. **NOT YET（撤回）**: 16-29 → ADKU Lemma 13 の `j-i+1` が偶数だと分かり、凸DCT不存在証明は未完成。
7. **残る high**: 14-06/14-09/14-10（critical graph密度）、14-13/14-14（ラベル数一様上界）、16-07/16-16（近似・overlapモデル）、16-29（凸DCT）、13-04/13-06（辺削除の量と漸近比）。
8. 上位5候補・各3方針の上限に達したため、上記完了項目と記録済み失敗以降の新規探索は停止する。
