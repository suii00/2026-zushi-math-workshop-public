# 問題09・11・12：原典の「脇の問い」全目録と選別

## 範囲・読み方

対象は Sun (arXiv:1309.1679v9)、Sothanaphan (arXiv:2512.11983v1)、Sloane (2013) と、利用者が指定した主要な後続文献・関連 OEIS コメントである。表示ページは各 PDF の printed page。短い引用は各項目15語以内に限定する。「現状」は、下記に列挙した文献の実本文と定理を照合した結果であり、「解消確認できず」は全世界的な未解決の断定ではない。未入手文献は中身を推測せず明記する。

分類：**(a)** 弱い量化・一様性・無限個存在・漸近で既知定理に載る見込み；**(b)** 小反例・有限構成・有限証書；**(c)** 解決済みまたは既知結果から短い証明；**(d)** 本体と同程度の構造的難関。派生命題は「派生」と明示し、原典の文そのものとは混同しない。

進行上の注意：このファイルの Stanley 部分の初期草稿には KSY2 に関する指数誤りがあり、主エージェントの査読で却下した。以下は訂正版で、正しい下界 $A(N)\gtrsim N^{1/(k-1)}$ と、原予想の指数 $(k-2)/(k-1)$ を区別する。主結果は Sun Conjecture 3.8 の反例（ledger #2）および A352641 の周期化で、証明は `proof.md` にある。

---

## 問題11：Stanley 数列まわりの明示的問い


## 範囲と分類

直接 PDF または著者公開 TeX を読んだ文献を中心に、数列そのものに関する明示的な問いを集めた。単なる証明中の "possible" や過去の数値評価は除く。頁は各 PDF の printed page（原 TeX の版と一致）である。分類は、**(a)** 弱量化・一様性・漸近へ既知定理を使う候補、**(b)** 小反例・有限証書の候補、**(c)** 解決済みまたは短証明、**(d)** 本体と同程度・構造的本体。「本体」は課題の $S(0,4)$ の成長問題。「解消確認できず」は全世界的な未解決の断定ではなく、今回直接照合した範囲の記録である。

| ID | 原典の場所と15語以内の原文引用 | 量化の形 | 現在の解決状況と根拠 | 分類 |
|---|---|---|---|---|
| **本体1** | Sothanaphan, arXiv:2512.11983v1, p.1, Conj.1: “does not have growth rate $\Theta(n^2/\log n)$” | $S(0,4)$ について $\Theta$ を否定し、上から $O(n^2/\log n)$、下からある $\delta>0$ で $\Omega(n^{2-\delta})$（infimum of admissible $\delta$ が正） | 未解決。原論文は数値証拠で、数値を証明と混同できない。従来型 $\Theta(n^2/\log n)$ も証明されていない | 本体 |
| OS1 | Odlyzko–Stanley (1978), pp.1–2: “It remains an open problem to find this least possible rate of growth.” | 全ての 3-AP-free $0=b_0<b_1<\cdots$ について可能な最小増加率 | 原 memo で明示。Stanley 貪欲列に限らない広い問題。現状は今回の照合では確定せず | (d) |
| OS2 | 同, pp.3–4: “We have no idea of how to prove ...” | irregular な全 $k$ で、単純記述がなく同じ成長率か；別の irregular が後で “straightens out” するか | Type 1/2 二分法として Rolnick, Conj.1.1 に継承。S(0,4) の本体を含む | (d) |
| OS3 | 同, p.4: “A simple heuristic argument (which should not be difficult to make rigorous)” | 確率モデル $p_n$ の漸近 $p_1+\cdots+p_N\sim C\sqrt{N\log N}$。実際の Stanley 列ではない | 原 memo では未証明の heuristic。これを Stanley 列そのものの定理とみなしてはいけない | (a) |
| OS4 | 同, p.4: “it would be interesting to develop a general theory” | $x+y+z=3w$ を避ける貪欲列など、他の線形方程式への一般化 | 具体列の4進記述は memo が主張するが証明なし。一般理論は明示問いとして残る | (d) |
| OS5 | 同, p.5: “robustness of the regularity of the $S(k)$” | regular な初期列に近い全 finite 3-free perturbation で regularity が保たれるか | 具体例の観察のみ。後の independent/regular 理論の直接の一部にはならない広い問い | (d) |
| EG1（本文未入手） | Erdős–Graham (1980), p.22（Erdős Problems #271 が転記）: “Can the $a_k$ be explicitly determined? How fast do they grow?” | 全 $n$ の $A(n)=S(0,n)$ の明示表示と成長 | **1980年の原書本文は未入手**。Erdős Problems #271（2026-01-20 編集）を現状の二次照合に使い、追加問題を推測しない | 本体 |
| EP1（原紙未入手） | Erdős et al. (1999), Problem 1；Moy, arXiv:1101.0022v3, p.1 が原文転記: “grows faster than $x^{1/2-\epsilon}$?” | 全 finite $A$、全 $\epsilon>0$ で $S(A,x)$ | **解決**。Moy, Theorem 1.1：$S(A,x)\ge(\sqrt2-\epsilon)\sqrt x$（十分大きい $x$）。原1999論文自体は未入手 | (c) |
| EP2（原紙未入手） | Erdős et al., Problem 2；Moy v3, p.3: “$S(A,x)\ll x^{\alpha+\epsilon}$ for some constant $\alpha<1$” | ある $\alpha<1$ が各 finite $A$ に存在するか | 解消確認できず。Moy v3 と Rolnick–Venkataramana §4 は未解決と明記。下側は $\alpha\ge\log_3 2$ が必要 | (d) |
| EP4（原紙未入手） | Erdős et al., Problem 4；Moy–Rolnick, arXiv:1502.06013v1, §5: “whether there exists a Stanley sequence ...” | ある Stanley 列で $\liminf(a_{n+1}-a_n)=\infty$ | 解消確認できず。Moy–Rolnick, Cor.5.2 は任意に大きい liminf の構成（弱い版）で、無限は未解決 | (d) |
| EP6（原紙未入手） | 同じく Moy v3, p.3: “Problem 6 ... more general class ... maximal 3-free sets” | maximal 3-free 列で gap が無限大へ発散するものがあるか | **解決（肯定的）**。Moy–Rolnick p.2 は Savchev–Chen (2006) の構成を明示。Stanley 列そのものではない | (c) |
| Moy1 | Moy, arXiv:1101.0022v3, p.3: “It would be interesting to generalize our results to ‘$k$-free’ Stanley sequences” | 全 $k$-free Stanley 列へ counting lower bound を一般化 | 派生として、order $r\ge3$ の全列で $S(N)\ge(\sqrt2-\varepsilon)\sqrt N$ を独立証明（排除整数を AP の最初の2項の組へ単射に割り当てる）。$k=3$ が Moy, Lemma 2.4 | (c)（派生） |
| DC1 | Dai–Chen, *On the counting function of Stanley sequences* (2013), p.92, Problem 1: “$\limsup S(x)/\sqrt{x}<+\infty$?” | ある finite 3-free $A$ で limsup が有限か | 解消確認できず。同 paper の Theorem 1 は $\limsup\ge1/\sqrt\tau>1.77$ で逆向きの普遍的下界 | (a) |
| DC2 | 同, p.92, Problem 2: “$\liminf S(x)/\sqrt{x}<+\infty$?” | ある finite 3-free $A$ で liminf が有限か | 解消確認できず。Moy は全列に $\liminf\ge\sqrt2$ | (a) |
| R0 | Rolnick, arXiv:1408.1940v1, p.2, Remark: “if $c$ is so restricted, the conjecture is certainly false” | 原 Odlyzko–Stanley の Type 1 を $c=1$ に限った版 | **反例あり**。$S(0,1,7)$ は $c=10/9$ を要する（同 Remark）。一般 $c$ を許す R1 とは別 | (c) |
| R1 | Rolnick, arXiv:1408.1940v1, pp.1–2, Conj.1.1: “one of the following two patterns of growth” | 全 Stanley 列に Type 1 または Type 2 | 未解決の広い二分法。S(0,4) を含む | (d) |
| R2 | 同, p.8, Conj.2.8: “$\beta(A)\ge0$ for all regular Stanley sequences” | 全 regular 列で、$a_{2^k-\sigma}=\alpha3^k+\beta2^k$ に対し $\beta\ge0$ | 解消確認できず。Rolnick–Venkataramana §4 も “further investigation” | (a) |
| R3 | 同, p.8, Conj.2.10: “All irregular Stanley sequences follow Type 2 growth.” | 全 irregular 列に $a_n=\Theta(n^2/\log n)$ | R1 と同じ広さ。Type 2 の実例も未証明（原論文 p.2） | (d) |
| R4 | 同, p.8, Conj.2.11: “Every regular sequence is faithful to its core.” | 全 regular $S(A)$ とその core；$a'_n<\omega(A')$ の各項を保持 | 解消確認できず | (b) |
| R5 | 同, p.10, Conj.2.15: “The range of the character function is exactly ...” | 全 character $\lambda\ge0$；例外 $\{1,3,5,9,11,15\}$ | **解決**。Moy–Sawhney–Stoner, arXiv:1708.01849, Theorem 9（達成可能性）。Moy, arXiv:1707.02037, Theorem 1.10（除外） | (c) |
| R6 | 同, p.17, Conj.4.1: “Then, $S^k(c,A)$ is defined and is a regular Stanley sequence” | regular $S(A)$、adequate $k$、及び式(6)の全 $c$ | 解消確認できず。Theorem 1.5 より広い shifted sequence の主張 | (b) |
| R7 | 同, p.24, Conj.4.7: “Every dependent Stanley sequence contains infinitely many deletable elements.” | 全 dependent Stanley 列に無限個の deletable 元 | 解消確認できず。有限構成の反例があれば (b) | (b) |
| R8 | 同, p.24, Conj.5.1: “Every 3-free set has a completion.” | 全 finite 3-free $A$ に、有限追加で regular な Stanley 列になる集合がある | 部分的：Moy–Rolnick, Prop.4.8（$\nu_3$ が相異、$a_1+a_2>a_n$）と Cor.4.9（二元 $\{0,a,b\}$） | (b) |
| RV1 | Rolnick–Venkataramana, arXiv:1408.4710v1, §4 p.10: “which integers are not the repeat factor” | 各整数が independent Stanley 列の repeat factor か | 同論文は全ての十分大きい整数を構成。小さい例外集合の完全記述は残る | (b) |
| RV2 | 同, §4 p.10: “every Stanley sequence ... $\Omega(n^{1+\epsilon})$” | 各 Stanley 列に、ある $\epsilon>0$ で下界 | 解消確認できず。EP2 の項による言い換えと同じ障害 | (d) |
| MR0 | Moy–Rolnick, arXiv:1502.06013v1, p.6: “modular sequences shown in Table 1 disprove this conjecture” | 旧来の「Type 1 $\Rightarrow$ regular (independent または dependent)」 | **反例あり**。Table 1 の modular sequences は independent/regular ではない。修正版が MR2 | (c) |
| MR1 | Moy–Rolnick, arXiv:1502.06013v1, p.2, Conj.1.2: “one of the following two patterns of growth” | 全 Stanley 列の Type 1/2 | R1 の再掲。Type 2 の一例も未証明 | (d) |
| MR2 | 同, p.7, Conj.3.4: “Type 1 growth if and only if it is pseudomodular.” | 全 Stanley 列；Type 1 と pseudomodular の同値 | 解消確認できず。pseudomodular $\Rightarrow$ Type 1 は Cor.2.6 と §3 | (d) |
| MR3 | 同, p.9, Conj.4.7: “Every 3-free set has a completion.” | R8 と同じ | R8 の部分的結果のみ | (b) |
| MR4 | 同, p.13, Problem 6.7: “Classify all $m$, as a function of $p$” | 奇素数 $p$ と全 $m$；$S_p(0,m)$ が modular（well-behaved）となる条件 | $p=3$ は $3^n,2\cdot3^n$ のみと予想。Sawhney–Tidor, Theorem 3.4 が $p>3$ の広い十分条件 $\mathcal A_p$ を与えるが iff は未解決 | (b) |
| MR5 | 同, p.14, Conj.7.1: “$a_n<s_n$ for all sufficiently large $n$.” | modular Stanley 列の存在；全ての十分大きい添字で $S(0)$ より小さく | 無限個の $n$ では例あり（同 p.14）。全ての十分大きい $n$ は未解決。`proof.md` §D に正確な $N<s_m$ 条件と障害 | (b) |
| MR6 | 同, p.14, Conj.7.2: “for all $n\ge n_0$, there exists ... $|A_n|=n$” | ある $n_0$ 以降の全基数の modular set の存在 | 累乗2、及び積による生成は既知。全ての十分大きい基数は解消確認できず | (b) |
| MR7 | 同, pp.14–15, Conj.7.3: “there exists a modular $p$-free set $A$ such that $|A|\ne(p-1)^n$” | 任意の $n\ge0$ で $(p-1)^n$ 以外の基数を持つ modular $p$-free set | 原論文は $p=3$ のみ解決と明記。他の $p$ の現状は直接照合では確定せず | (b) |
| MR8 | 同, p.15, Conj.7.4: “modular $p$-Stanley sequence ... $a_n<s_n$” | 各奇素数 $p$ で、$S_p(0)$ を全ての十分大きい添字で下回る modular 列 | 解消確認できず | (b) |
| MR9 | 同, p.15, Conj.7.5: “for all $n\ge n_p$, there exists ... $|A|=n$” | 各奇素数 $p$ で、十分大きい全基数の modular $p$-free set | 解消確認できず | (b) |
| Saw1 | Sawhney, arXiv:1706.05444v3, p.8, Conj.3.1: “there exists a near-modular set $A$” | 全 $\ell\ge1$；法 $3^{\ell+1}$、$|A|=2^{\ell+1}$、最大元 $2\cdot3^\ell$ または $4\cdot3^\ell$ | $\ell=1,2,3,4$ は明示構成。これを使わず Moy–Sawhney–Stoner (2018) が全 character を解いたため、動機は解消したが本予想の真偽は別 | (b) |
| Saw2 | 同, p.8, Question 3.2: “What characters can be achieved as characters of basic sequences?” | basic Stanley 列の character の全範囲 | 解消確認できず。奇数例 $S(0,1,7)$, $\lambda=7$ は記載 | (d) |
| ST1 | Sawhney–Tidor, arXiv:1506.07941v2, p.9, Conj.5.1: “if and only if $n\in\mathcal A_p$” | 奇素数 $p$ と全 $n$；$S_p(0,n)$ の modular 性 | $\Leftarrow$ は Theorem 3.4（$p>3$）。$\Rightarrow$ は解消確認できず | (b) |
| ST2 | 同, p.9, Question 5.2: “Under what conditions is $S_p(S\cup\{0,p^k,\ldots,i\,p^k\})$ ...?” | $S\subseteq\{1,\ldots,p^k-1\}$, $1\le i\le p-2$ の modular 条件 | 解消確認できず。Theorem 4.2 は別の十分条件 | (b) |
| ST3 | 同, p.9, Conj.5.3: “If $T$ is ... dominated by $x$, then $S_p(T)$ is ... modular.” | 各 $x$（$p$ 進桁に $p-1$ を含まない）とその dominated set 全体 | 解消確認できず。小反例の候補 | (b) |
| KSY1 | Kiss–Sándor–Yang, arXiv:1710.01939v1, p.3, Conj.1(i): “$\limsup A(n)/n^{(k-2)/(k-1)}<\infty$” | 各 $k\ge3$ で、そのような $AP_k$-covering $A$ が存在 | Theorem 3 は $(\log n)^{1/(k-1)}$ の余分な因子付き構成。関連する最新構成 arXiv:2609.02041v1 の本文証明は今回未検証で、ここでは根拠に採用しない | (a) |
| **KSY2** | 同, p.3, Conj.1(ii): “For any $AP_k$-covering sequence $A$” | 全 $AP_k$-covering 列について、ある $c_k>0$ で $A(n)/n^{(k-2)/(k-1)}>c_k$ | **証明誤りを却下**：単射は $N-n_0\le\binom{A(N)}{k-1}$ より $A(N)\gtrsim N^{1/(k-1)}$ しか与えず、必要な $N^{(k-2)/(k-1)}$ には $k\ge4$ で届かない。原予想は今回の攻略では未解決 | **(a)** |
| KSY3 | 同, p.4, Remark 2: “some sequences ... seems to be chaotic” | $a_0<3$ または $k<4$ の greedy 集合の分類（明示予想ではない） | 観察 remark。$a_0\ge3,k\ge4$ は Theorem 4 で区間和として完全記述 | (d) |
| Chen1 | Chen, arXiv:1711.00172v1, p.2, Problem 1.2: “Stanley sequence of order $k+1$ ... also an $AP_k$-covering sequence?” | $k\ge3$、両方の性質を持つ列の存在 | 解けず。`proof.md` §B に失敗した反証を記録。除外項だけを被覆する弱い版とは別の量化 | (d) |
| MSS1 | Moy–Sawhney–Stoner, arXiv:1708.01849v1, §4 p.9: “proving that any Stanley sequence follows Type II growth ...” | 少なくとも一つの Stanley 列に Type II を証明 | 現状の本体の一角。同論文自身は character conjecture を完全解決 | (d) |
| So1 | Sothanaphan, arXiv:2512.11983v1, p.2 §3.2: “theoretical analysis remains difficult” | $S(0,4)$ の自己相似・指数間隔の peaks/troughs の理論的説明 | 定量的な正式予想ではない。数値観察を証明として扱わない | (d) |

## 参照定理の仮定照合（解決マークの根拠）

- **Moy, Theorem 1.1**（arXiv:1101.0022v3, p.1）：任意の finite 3-free $A\subset\mathbb N_0$、任意 $\epsilon>0$、$x\ge x_0(\epsilon,A)$。EP1 の量化と一致。
- **Moy–Sawhney–Stoner, Theorem 9**（arXiv:1708.01849, p.2）：全 $\lambda\ge0$（例外集合以外）が independent Stanley sequence の character。**Moy, Theorem 1.10**（arXiv:1707.02037）は残る六値が不可能。合わせて R5 の exactly を得る。
- **Sawhney–Tidor, Theorem 3.4**（arXiv:1506.07941v2, p.4）：$p>3$ の素数かつ $n\in\mathcal A_p$。$p=3$ や全 $n$ へ拡張していない。
- **Moy–Rolnick, Prop.4.8/Cor.4.9**（arXiv:1502.06013v1, pp.9–10）：$\nu_3$ の相異など、仮定を落として全 3-free set に拡張していない。
- **Moy–Rolnick, Cor.5.2**（同 §5）：任意に大きい有限値の $\liminf(a_{n+1}-a_n)$ を実現する列。これは $\liminf=\infty$ ではない。

---

## 問題09：Sun 原典の置換・円順列の明示的問い

出典は [Sun v9](https://arxiv.org/abs/1309.1679v9)。頁は PDF printed page。「解消確認できず」は今回の照合範囲のことで、原典の有限計算値だけを保証としない。

### 09A：Remark 1.2–Remark 1.5 と Conjecture 3.1–3.9

| ID | 原文引用（15語以内）・所在 | 量化の形 | 現在の状況と根拠 | 分類 |
|---|---|---|---|---|
| 09-R1.2 | “how to construct a suitable permutation”, Remark 1.2, p.2 | 全ての $n>2$ と実数 $a_1<\cdots<a_n$。閉じた和の衝突があるとき、隣接和が相異なる円順列を構成 | 原文は $i>2,n=4$ のみ。以下で全 $i$ に完全証明（`proof.md`）。衝突なしは恒等置換 | **(c)** |
| 09-R1.4 | “Theorem 1.4 remains valid”, Remark 1.4, p.3 | 全ての奇数 $n>2$：既約剰余系 $a_j$ の円で差 $a_j-a_{j+1}$ も既約剰余系 | Thm.1.4 は奇素数冪のみ。一般奇数は照合範囲で完解未確認 | (d) |
| 09-R1.5 | “was later confirmed by N. Alon and J. Bourgain”, p.3 | 初期版の、平方剰余の円で隣接差・和も平方剰余という2予想 | Thm.1.5 と Remark 1.5 が解決を明記 | **(c)** |
| 09-3.1 | “there is a permutation”, Conj.3.1, pp.8–9 | 全実数集合と始点から絶対差が相異なる路 | 両端点は Thm.1.1、等差集合は Monopoli Thm.2、低エネルギー $E(A,A)=c|A|^2,c<5/2$ は同Thm.3。一般は部分解決 | (a)/(d) |
| 09-3.2 | “there exists a permutation”, Conj.3.2, pp.8–9 | 有限アーベル群の $n$ 点について、非可除・Sylow条件の下で始点固定の相異差路 | $A=G=Z/nZ$ 偶数は Thm.1.2(ii)。Klein四元群の除外は明記。一般は原典予想 | (c)/(d) |
| 09-3.3(i) | “There always exists a numbering”, Conj.3.3(i), p.9 | 奇数位数群の全 $n>2$ 点で隣接和が相異なる円順列 | torsion-free 類似は Remark 3.3。一般の全称は照合範囲で完解未確認 | (d) |
| 09-3.3(ii) | “If $n\nmid|G|$”, Conj.3.3(ii), p.9 | 同条件かつ $n\nmid|G|$ で隣接差が相異なる円順列 | **偽**。全ての奇数 $N\ge5$ と任意の $N-2$ 点で反例。最近の公開反例を独立検算 | **(b)** |
| 09-3.4(i) | “there is a numbering”, Conj.3.4(i), pp.9–10 | $|A|=n>3$, $|G|\not\equiv0\pmod3$ で $a_j+2a_{j+1}$ が相異 | torsion-free は Thm.1.3。有限群の全称は原典予想 | (c)/(d) |
| 09-3.4(ii) | “we can write $A$”, Conj.3.4(ii), p.10 | 同濃度 $A,B$ について $a_j+2b_j$ または $2a_j+b_j$ が相異 | $A=B,n=4$ は著者証明。奇数位数では Arsovski の Snevily 定理へ帰着。一般は原典予想 | (c)/(d) |
| 09-3.5(i) | “all the $q$ sums are primitive elements”, Conj.3.5(i), p.10 | 素数冪 $q>7$、$F_q$ 全点の円で隣接和が原始元 | She Thm.1.2(1): $q>18\,888\,871$。素数体は Remark 1.3 により $p>61$ にも既知結果あり。小残りをここでは検算しない | (a)/(d) |
| 09-3.5(ii)+ | “all the $n$ adjacent sums”, Conj.3.5(ii), p.10 | 素数 $p=2n+1>19$、$[n]$ の円で和が原始根 | She Thm.1.2(2): $p>562\,582\,021$ | (a)/(d) |
| 09-3.5(ii)− | “all the $n$ adjacent differences”, 同 | 素数 $p=2n+1>13$、$[n]$ の円で差が原始根 | She Thm.1.2(3): $p>3.661\times10^{52}$ | (a)/(d) |
| 09-3.6+ | “all the $n$ adjacent sums”, Conj.3.6, p.11 | $p>19$、非零平方剰余の円で和が原始根 | Thm.1.5 は「和が平方剰余」であり原始根条件とは違う。完解未確認 | (d) |
| 09-3.6− | “all the $n$ differences”, 同 | $p>13$、同集合で差が原始根 | 同上。She の $[n]$ の定理は頂点集合が違うので適用不可 | (d) |
| 09-3.7(i) | “are quadratic residues modulo $p$”, Conj.3.7(i), p.11 | $p=2n+1>11$、円順列の $i_j^2\pm i_{j+1}$ が平方剰余 | 原典例 $p=23$ のみ。一般完解未確認 | (d) |
| 09-3.7(ii) | “are primitive roots modulo $p$”, Conj.3.7(ii), p.11 | $p=2n+1>13$、同2式が原始根 | 単純な $(1+g)$ 構成では頂点と辺を同時に扱えず。未解決 | (d) |
| 09-3.8 | “let $a_0$ be any element”, Conj.3.8, p.12 | 素数冪 $q>7$ と全 $a_0$、非零元の円で $a_0+a_ja_{j+1}$ が原始元 | **偽**。**F11, a0=2** の反例（ledger #2）。Luo–She は $q>18\,888\,871$ と $a_0=0,q>4$ のみ | **(b)** |
| 09-3.9 | “coprime to both $n-1$ and $n+1$”, Conj.3.9, p.12 | $n>0,n\ne2,4$、両端 $0,n$ の円で隣接和が $n\pm1$ と素 | 奇数 $n$ は Remark 3.9(ii) の2構成。偶数側は完解未確認 | (c)/(d) |
| 09-R3.9 | “We also guess”, Remark 3.9(i), p.12 | $n\pm1$ を $2n\pm1$ に置換した強化 | 原構成の末尾和 $2n-1$ が新しい法に反するためそのままは使えない。全形の解消未確認 | (b)/(d) |

### 09B：Conjecture 3.10–3.16 と関連 remark

| ID | 原文引用・所在 | 量化の形 | 現在の状況と根拠 | 分類 |
|---|---|---|---|---|
| 09-3.10(i) | “are also pairwise distinct”, Conj.3.10(i), p.12 | 非零実数集合（例外 (a)–(c) を除く）で隣接和・積が同時に相異 | 原典の3例外を除く一般形は完解未確認 | (d) |
| 09-3.10(ii) | “are also pairwise distinct”, Conj.3.10(ii), pp.12–13 | $n>3$ 非零実数集合で有向隣接差・積が同時に相異。例外は $\{\pm s,\pm t\}$ | **偽**。$A=\{2,3,4,6\}$ はその例外形でないが反例。公開反例を独立検算 | **(b)** |
| 09-3.11 | “belong to the set”, Conj.3.11, p.13 | 各 $n>0$、隣接和 $k$ が $6k-1,6k+1$ の双子素数 | Remark 3.11 が明示する通り双子素数予想を含意（証明は `proof.md`）。全 $n$ の存在側は未解決 | (d) |
| 09-R3.11 | “similar conjectures”, Remark 3.11, p.13 | cousin/sexy 等への類似円順列 | v9 自体は式を与えず推測で補えない。精密文は次の OEIS 項目へ分離 | 定式化不足 |
| 09-Filz | “for any $n=2,4,6,\ldots$”, Remark 3.11, p.13 | 各偶数 $n$、$[n]$ の円で隣接和が素数 | She Thm.1.1 は十分大きな全ての $n$（$[2n]$ の準備）で解決。全 $n$ は She 自身も open と明記 | **(a)/(d)** |
| 09-3.12 | “are of the form”, Conj.3.12, p.13 | $n>2$、隣接和 $k$ が $(p+1)/6$、$p$ は Sophie Germain 素数 | 最大頂点の和を見れば SG素数の無限性を含意（派生証明）。全 $n$ は未解決 | (d) |
| 09-3.13(i) | “all the $2n+2$ numbers”, Conj.3.13(i), p.13 | $|i_j\pm i_{j+1}|$ が全て $(p-1)/2$（奇素数 $p$） | $n=9$ の例のみ。全形未解決 | (d) |
| 09-3.13(ii) | “all the $n+1$ numbers”, Conj.3.13(ii), p.13 | $n>0,n\ne2,4$、$|i_j^2-i_{j+1}^2|$ が $(p-1)/2$ | $n=5$ の例のみ。全形未解決 | (d) |
| 09-3.14 | “with $i_0=0$ and $i_n=1$”, Conj.3.14, p.14 | $n>0,n\ne4$、両端指定で $i_j^2+i_{j+1}$ が $(p-1)/2$ | Remark は端点 $i_n=1$ が必要と証明（`proof.md` で補完検証）。存在側は未解決 | (c)/(d) |
| 09-3.15(first) | “any positive integer”, Conj.3.15, p.14 | $i_j^2+i_{j+1}=(p-1)/4$, $p\equiv1\pmod4$ | $n=9$ の例。全形未解決 | (d) |
| 09-3.15(second) | “with $j_0=0$ and $j_n=1$”, 同 | $j_t^2+j_{t+1}=(p+1)/4$, $p\equiv3\pmod4$、両端指定 | 端点1の必要性を検証。存在側は未解決 | (c)/(d) |
| **09-3.16a（本体）** | “are all prime”, Conj.3.16 第一文, p.14 | $n>5,n\ne13$、$[n]$ の円で $ab-1$ が全て素数 | **本体。未解決**。v9/OEIS は予想。$n=23$ と依頼文の $n\le2001$ の証人は再計算していない。次数含意は下の派生 D1 | **(d)** |
| 09-3.16b | “$2i_1i_2-1$”, Conj.3.16 第二文, p.14 | $n>1$、同じ円で $2ab-1$ が全て素数 | 別の全称予想。一般証明・反例は今回未確認 | (d) |
| 09-3.16c | “$2i_1i_2+1$”, 同（resp.） | $n>0,n\ne4$、同じ円で $2ab+1$ が全て素数 | $n=4$ は頂点4の許容近傍が2だけで不可能と直接証明。一般形は未解決 | (d) |

Sun v9 pp.12–15 の残る Remark は、証明済みの例・データ案内であり独立の未解決問題を追加しない。Remark 3.14 の “To illustrate Conjecture 3.16” は、直前の式は 3.14 の $i^2+j$ 型なので相互参照の不整合として記録し、新しい予想とは数えない。

### 09C：関連 OEIS の精密形と主要後続文献の問い

| ID | 出典・引用・量化 | 現在の状況と根拠 | 分類 |
|---|---|---|---|
| 09-A228886 | A228886 COMMENTS: “for any positive integer $n$”。端点 $0,n$、全隣接和が $2n\pm1$ と素 | **偽**。$n=2$ は唯一の並び $(0,1,2)$ で和 $1,3,2$、$\gcd(3,3)>1$。v9 の $n\ne2,4$ を保つ版への反証ではない | **(b)** |
| 09-A228917(3) | $n>3$、隣接和 $k$ が $6k+1,6k+5$ 素数（cousin） | 円予想が真なら最大頂点の和から cousin pairs が無限個と出る。無条件の円には未解決 | (d) |
| 09-A228917(4) | $n>4$、隣接和 $k$ が $2k-3,2k+3$ 素数（sexy） | 同型の条件付き帰結のみ。全形未解決 | (d) |
| 09-A229232 | $ab-1$ / $2ab\pm1$ の Sun 予想。$a(13)=0$、$a(23)$ 等の有限データ | 原典の該当項目と一致。有限計算値を証明には使わない | (d) |
| 09-Field±1 | A229232 COMMENTS (2)：C3.8 の $a_0=-1$ / $a_0=+1$ の特別形 | Luo–She Thm.1.2 は $q>18\,888\,871$ なら両方に適用可能。小場合の全分類は未処理 | (a) |
| 09-PrimeDiff | Chen–Fu–Guo–Sun：全 $n\ge5$ で $[n]$ の円順列の全隣接差が素数 | **解決済み**。Beyond Hamiltonicity..., arXiv:2003.00729 Cor.2.4 が証明 | **(c)** |
| 09-PrimeDiffCount | 同 Remark §4：素数差グラフの辺素 Hamilton 閉路数の漸近 | Green–Tao を使う Cor.4.7 は「各 $t$ に或る $n(t)$」だけで、全ての大きい $n$・$n/\log n$ には未完 | **(a)/(d)** |
| 09-Bradley | “is there a value for which the task is impossible”：$k+\pi_n(k)$ が素数 | **なし**。P. Bradley, arXiv:1809.01012 Prop.2.5 が全 $n$ に構成 | **(c)** |
| 09-CFG-Q5 | CFG §4：“Is there a prime $p<2n$ such that $2n+p$ is also a prime” | **解決未確認**。各偶数が素数差となる関連の強い問題で、単なる完全マッチングより強い | (d) |
| 09-CFG-Q6 | 同：$2n+p_1,2n+p_2$ 素数かつ $\gcd((p_2-p_1)/2,n)=1$ | 原文 “so far a proof has eluded us”。She の漸近 Hamilton 性はこの特定条件を示すものではない | (d) |

### 09D：明示した派生命題と見込み順

| ID | 原典との関係と派生命題 | 結果・残る正確な穴 | 分類・順位 |
|---|---|---|---|
| 09-D1 | **Conj.3.16 から一段弱化**：条件を満たす円がある各 $n$ では、相異なる $b,c<n$ と素数 $nb-1,nc-1$ が存在し、しかも2素数は $n(n-1)$ 未満 | 証明済み。逆は $n=3$ で偽。全ての $n$ に対する条件そのものは、最小素数 $P(-1,n)$ 型の評価が残る。Linnik $q^5$ や GRH $(\varphi(q)\log q)^2$ は元の窓より大きい | **(c)**（含意の証明。全体は未解決） |
| 09-D2 | **対数窓＋ほとんど全ての $n$**：各 $A>0,C>2A+13$ で、$b\le\lfloor n(\log n)^C\rfloor$ に $nb-1$ 素数が2個未満の $n\le N$ は $O(N(\log N)^{-A})$ | **完全証明**（BV・素数冪除去・dyadic和）。元の窓 $b<n$・全 $n$・Hamilton 性は別問題 | **(a)、上位** |
| 09-D3 | **完全マッチングの存在**：CFG §1 “can we say something more than a perfect matching” から、素数和 $G_{2n}$ の個数 $\mu(2n)\ge\pi(4n-1)-\pi(2n)$、特に $n\ge2$ で2個 | **完全証明**。SGM12 Thm.1 の $k=2,3$ に載る。「辺素な2個」でも Hamilton でもない | **(a)、上位** |
| 09-D4 | **奇偶構造**：$ab-1$ 円の奇数–奇数辺は $\{1,3\}$ に限り、奇数 $n$ では必須。奇数 $n$ ならそれを切って奇偶交互 path に同値。偶数 $n$ は2型 | 完全証明。流れの最小 cut・flow 条件への昇格は残る。次数含意だけでは不十分 | (c)、方針補助 |
| 09-D5 | **非線形性の判定**：固定 $n$ では PNT-AP で $\#\{b\le B:nb-1\in\mathbb P\}\sim nB/(\varphi(n)\log(nB))$ | 完全証明。しかし $B=n-1$ には通用せず、$nb-1$ は $(n,b)$ のアフィン線形形式でもない。Green–Tao の一様係数・線形系の仮定には載らない | (c)、本体側の障害 |

---

## 問題12：Van Eck 数列と関連列・Gijswijt 関連文献

### 12A：標準列と OEIS コメント

出典：[Sloane 2013 §8.3](https://ami.uni-eszterhazy.hu/uploads/papers/finalpdf/AMI_41_from219to234.pdf)、[A181391](https://oeis.org/A181391)、Sloane 2016 講演 *Low-Hanging Fruit from the OEIS*。Sloane 原文の $a(1)$ 始点を使う。

| ID | 出典・短い原文引用・量化 | 現在の状況と根拠 | 分類 |
|---|---|---|---|
| 12-main | “every number appears in the sequence”, Sloane §8.3 p.231：$\forall x\in\mathbb N_0\,\exists n:a(n)=x$ | **本体、未解決**。Sloane は “merely conjectures”、A181391 も現行 Conjecture (iii) | **(d)** |
| 12-limsup | Sloane §8.3 “lim sup $a(n)/n\approx1$”（2016 は $=1$） | 未解決。片側 $\le1$ は $a(n)<n$。Jordan Linus の $\limsup a(n)/\sqrt n\ge1$ より十分に強い | (a)/(d) |
| 12-zero gaps | “gaps between 0’s are about $\log_{10}n$”, 2014講演 | 誤差・平均か個別かが未定義のため、そのまま命題化しない。A171889 等の有限データは証拠でない | 厳密化要、(a) |
| 12-pairs | Kozma 2016: 全 $(x,y)$, 但し $(1,1)$ と $x>0$ の $(x,x+1)$ を除く | **未解決**。Rokicki 2019 が禁止対を補足。$y=0$ の部分は本体と同値なので全対予想は本体より強い | (d) |
| 12-Ek | Chen 2019：“The long-term behavior … appears to be the same for all $k$” | 原文は $k\le9,2^{25}$ 項までの観察。下の派生 V2 で全 $k$ の無限零・非有界・$\limsup a_n/\sqrt n\ge1$ は証明できるが、全長期挙動の共通性ではない | **(a)** |
| 12-periodic | Sloane 2016 p.15：“There is no nontrivial cycle” | **偽**。De Muynck 2019 の長さ42の初期語が反例。独立に四周期検証。最短42の主張はここでは扱わない | **(b)** |
| 12-zero frequency | A171896：“Maybe constant times $n/\log(n)$?”、初期の密度 $0.136$ | 未定義の漸近観察。Chaffin $Z(10^{12})=90\,689\,534\,032$ は有限データのみ | (a) |
| 12-Chen-escape | Po-chia Chen 追記：average escape time $T(n)$、search time $S(n)$、$m\sim T+S+1$ | “definable”“average” と誤差が未定義で、確率仮定も置く。独立した厳密問いにはしない | 厳密化要、(a) |
| 12-working grow | A275668: “How fast does it grow?” | working-set 変種での $k-1$ の初出位置の増大度。観察 $t_k\sim k^t$ ($1<t\le2$) は証明でない | (a) |
| 12-working pairs | A268755：$(1,1)$ 以外の全ての連続対 | 未解決。全ての正整数が現れるという同ページの定理とは別で、$y=0$ の部分だけはその定理から従う | (b)/(d) |
| 12-working infinite | A275668：“Conjectured to be infinite” | Kozma が A268755 に定理と証明を掲載しているため文献上解決 | **(c)** |
| 12-A341846-sum | A341846：“Is it true $a(n)+a(n+1)<n$?” | 解消未確認。興味深いが別の規則の列なので、m12 の標準列 VE2 は適用できない | **(b)** |
| 12-A341846-records | 同：“Do records ever arise from rule 1?” | 解消未確認。重複値があるため単純な pigeonhole は使えない | (b) |
| 12-A341846-all | 同：“Does every number appear?” | 未解決。0 の無限個との関連だけが原典コメントにある | (d) |
| 12-A276457 | “will every natural number eventually appear?” | 未解決。5000項・100000項の観察は証明でない | (d) |
| 12-A334052 | “Conjecture: this sequence is defined.” | 各段階で nonempty partial sum の存在。未解決。最初の停止位置を探す形 | **(b)** |
| 12-A340500 | “$M(n)\mathbin{\rm AND}a(n)=a(n)$” | 未解決。running maximum の全中間段階の解析が必要。He preprint の主結果一覧にはない | (a) |

### 12B：原文明記の変種への解答と明示した派生命題

| ID | 原典の問い / 派生命題 | 結果と完全性 | 分類・順位 |
|---|---|---|---|
| 12-mod-period | A352641：“Is $E_n$ eventually periodic for all $n$?” | **肯定（完全証明）**。現項・時刻と最新出現位置の mod $n$ を状態に取れば状態数 $\le n^2(n+1)^n$ で最初の反復まで $T+p$ が同じ上界。任意有限初期語も同じ | **(c)、上位** |
| 12-A340488-zero | A340488：全 $n,i$ で $\pi_0(n)\ge\pi_i(n)$。最初の $\pi_0=m$ 到達では全 $i>0$ が $\pi_i<m$ | **真**。Zixuan He 2026 Theorem 5 で既に解決。XOR の可逆性と source/label の一意性を独立に証明 | **(c)** |
| 12-A336033 | A340488 の departure label が A336033。零位置が A336190 | **真**。He Corollary 1 で既解決。自己参照の $\oplus$ 望遠和と最初到達で独立に検証 | **(c)** |
| 12-A340494-GF | A340494 の初出位置母関数、$w_j=(5\cdot4^j+10)/6$ と各種 2 冪周期 | He Theorems 2–4 で解決。本プロジェクトの独立新証明は不要 | (c) |
| 12-VE1 | **派生**：$a(n)=n-c$ の正解の分類 | **完全証明**。各 $c$ で高々1個、存在は $a(c-1)$ の再出現と同値、最初の再出現 $r$ により唯一の解 $n=r+1$。$c=2$ は $n=3$ | **(c)** |
| 12-VE2 | **派生**：$S_C=\{n\ge2:a(n)+a(n+1)\ge n-C\}$ の一様評価 | **完全証明**：$|S_C|\le(C-1)+C+(C-1)=3C-2$。$S_1=\{2\}$、$S_2=\{2,3,4,9\}$。従って $n\ge3$ で隣接和 $\le n-2$、等号は $3,4,9$ | **(c)、上位** |
| 12-V2 | **派生**：A340488ではなく単一初期値の $E(k)$ 全てで、無限個の0、非有界、$\limsup a_n/\sqrt n\ge1$ | **完全証明**。Van Eck の周期後退を $a_2=0$ まで戻す点と、零計数・最大零間隔の場合分け。有限初期語一般では $(0,1,1)$ が反例なので限定が必要 | **(a)** |
| 12-VE-limit | **派生**：$a_n=n-1$（問題文の0始点）は初項以外存在できるか | 初等的に不可能。Sloane の1始点で生成項は $a_n\le n-2$。$a_n=n-2$ は $n=2,3$ のみ。原問題ではなく索引確認 | (c) |

### 12C：Gijswijt《curling number》関連（Sloane §8.2 と CLSW 2013）

Gijswijt は Van Eck 論文の後続著者ではなく、直前の §8.2 の著者である。[CLSW, JIS 16 (2013) 13.4.3](https://cs.uwaterloo.ca/journals/JIS/VOL16/Sloane/sloane3.pdf) の出版最終版を使い、Open Questions 1–12 を全て列挙する。

| No. | 原文引用・量化 | 現在の状況と根拠 | 分類 |
|---|---|---|---|
| C0-CNC | “The conjecture remains open”：全有限非空整数列が最終的に 1 に到達するか | **未解決**。van de Pol 2025 も未解決とする。2,3 限定でも今回は完結せず | **(d)** |
| C0-growth | Gijswijt 列の各 $n\ge4$ の初出位置 | **解決**。L. van de Pol, *The Growth Rate of Gijswijt’s Sequence*, Theorem 1 が塔型位置の両側評価を与える | **(c)** |
| C0-merge | 1を含まない列の $S^{(\infty)}=S^{(e)}G$ | **CNC 条件付きで解決**。CLSW Theorem 23 | **(c)** |
| C1 | CNC を 2’s と 3’s だけで示せるか | 解消未確認 | (d) |
| C2 | $\Omega(n)$ の $n>48$ の厳密値 | 数値更新なので成果候補から除外 | 対象外 |
| C3 | “What is the asymptotic behavior of $\Omega(n)$?” | 解消未確認 | (a) |
| C4 | 長さ22,48,77の good starting sequences を一般化できるか | 代数的構成を求めるが、要求精度は未指定。解消未確認 | (a) |
| C5 | Conjecture 2：record 達成列が一意で P2–P4 を持つか | 有限反例探索可能。解消未確認 | (b) |
| C6 | Shirshov’s theorem を修正して 2/3 CNC に適用できるか | 修正形未指定。手法候補であり命題として曖昧 | (a) |
| C7 | Theorems 8,20 の $p(n,k),p'(n,k)$ 版の類似公式 | 解消未確認 | (a) |
| C8 | $c(n,k)$ のより明示的公式、特に $c(n,1)$ の200項に合う公式 | Myat, Zenodo 2026 の抽象に公式の主張はあるが、本プロジェクトでは本文証明を未検証 | (a) |
| C9 | $t(n,i)$ の公式または再帰 | 解消未確認 | (a) |
| C10 | $t(n,i)$ の分布を説明するより良い確率モデル | 「より良い」が未定義。データモデルなので成果候補外 | 対象外 |
| C11 | “Do doubly rotten sequences exist?” | $\tau(2S)<\tau(S)$ かつ $\tau(3S)<\tau(S)$ となる有限列があれば直接の反例。原 Conjecture 22 は非存在を主張 | **(b)** |
| **C12** | Theorem 23 後：1を含み1で終わらない全ての $S$ に $S^{(\infty)}=S^{(e)}G$ か（§6 Q12） | **偽（完全な反例）**。$S=(1,2)$ は $\tau=0$ で、実際は $1211212\cdots$、右辺 $(1,2)G$ は第7項が1、よって異なる。長さ2で最小。**CNC 自体には無関係** | **(b)、上位** |
| C13 | §3.7：$\lim c(n,1)/2^n=0.270043395258\ldots$ | 原論文が値の存在・正しさとも証明していない。有限項の延長は証拠でない | (a) |
| C14 | §2.2：record 保持列の間に neutral prefix が必ず存在するか | doubly rotten 非存在から従う背景。unproven と原文明記 | (a) |

### 12D：$a(n)=n-c$ と零の密度に関する補遺

m12 の VE1/VE2 は OEIS に現れる `a(n)+a(n+1)<n` と `i-a(i)` の一意性 remark からの**派生**であり、前存在する対・全値出現を解いたものではない。固定 $C$ の帯が有限というだけで、$C$ が $n$ と同時に増える大きな項を制御できず、$\limsup a(n)/n\ge1$ には届かない。頻度上界 $C(C+1)/2\le N$ は Workshop の公開値として扱い、新たな独立証明とはしない。

---

## 第2段の総合順位と停止時の状態

| 順位 | 対象 | 型 | 最終状態 |
|---|---|---|---|
| 1 | Sun Conjecture 3.8 の全 $q,a_0$ | (b) 小反例 | **REFUTED（ledger #2）** |
| 2 | A352641 の最終周期化 | (c) 有限状態 | **PROVED** |
| 3 | Moy の $k$-free 一般化 remark（派生指定） | (a)/(c) 一様 counting | **PROVED**（全 order $r$ で $(\sqrt2-\varepsilon)\sqrt N$） |
| 4 | CFG §1 完全マッチングの個数（派生） | (a) SGM 区間定理 | **PROVED**（$\mu(2n)\ge\pi(4n-1)-\pi(2n)$） |
| 5 | Conj.3.16 からの対数窓＋ほとんど全ての $n$（派生） | (a) BV | **PROVED**（$O(N(\log N)^{-A})$） |
| 補充 | CLSW §6 Q12 | (b) 最小反例 | **REFUTED**：$(1,2)$ |

上記5候補の攻略を終えた後は新規探索を止めた。本体の $ab-1$、$S(0,4)$ の $O(k^2/\log k)$、標準 Van Eck の全値出現はいずれも未解決である。

## 上位の未解決候補と欠けている補題（参考；全部を解いたわけではない）

1. **Sun Conjecture 3.16 本体**：頂点条件から全体へ行くには、素数 AP の $b<n$ に加えて、全頂点の degree/connectivity/independence を一様に抑える解析評価、または flow/cycle-merging の算術的理由が必要。Dirac 型最低次数2だけでは不足。
2. **Moy–Rolnick Conjecture 7.1**：法 $N$・要素数 $m$ の modular set で **$N<s_m$** を一つ構成する補題が欠けている。逆に全表示で $N\ge s_m$ なら反証になる。Table 1 の既知6例は全て obstruction に入る。
3. **標準 Van Eck $\limsup a(n)/n=1$ と全値出現**：零計数が $\sqrt n$ と大きい零間隔を与えるだけでは足りない。$Z(N)/N\to1$（十分条件の一つ）や、無限個の新値の集合が $\mathbb N_0$ 全体であることが必要。VE2 の固定帯はこれを与えない。
4. **Kiss–Sándor–Yang Conjecture 1(ii)**：$k\ge4$ では $A(N)\gtrsim N^{1/(k-1)}$ から、必要な $N^{(k-2)/(k-1)}$ へ至る新しい構造補題が必要。初版の単射計数だけでは進まない。最新 preprint arXiv:2609.02041v1 は反証の領域を主張するが、本プロジェクトは本文証明を確認していない。

## 検索語・照合資料と未入手資料

検索語は、元の英題・arXiv ID、 `\"Conjecture 3.8\" primitive elements Sun`, `\"nb-1\" prime \"almost all\"`, `\"can we say something more than a perfect matching\"`, `\"k-free\" \"Stanley sequences\"`, `\"On generalized Stanley sequences\"`, `\"A352641\" \"eventually periodic\"`, `\"Van Eck\" \"nontrivial cycle\" 42`, `\"curling number conjecture\" \"does not end with 1\"`, zbMATH `ti:"Stanley sequences"`（11件）, arXiv/出版社本文、OEIS 現行コメントである。

主な照合本文は Sun v9；She arXiv:2609.19114；Luo–She arXiv:2610.06289；CFG arXiv:1804.07104 と arXiv:2003.00729；SGM arXiv:1212.2785v3；Sothanaphan v1；Odlyzko–Stanley 1978；Moy v1/v3；Dai–Chen 2013；Rolnick；Rolnick–Venkataramana；Moy–Rolnick；Kiss–Sándor–Yang；Chen；Sawhney–Tidor 等の該当定理；Sloane 2013・2016；A181391, A229232, A228886, A228917, A352641, A340488 等の OEIS 資料；CLSW 2013 最終版；van de Pol；Vaughan；Xylouris；Lamzouri–Li–Soundararajan；Green–Tao。

**未入手**：Erdős–Graham (1980) と Erdős–Lev–Rauzy–Sándor–Sárközy (1999) の原紙；Lindhurst thesis；Filz と Guy の原資料；Shang–Li–Zhang (2025) 全文；Savchev–Chen；一部 OEIS 添付追加ノート。これらについては、入手可能な後続文献が逐語的に転記・明記する内容だけを扱い、内容を推測で埋めていない。Semantic Scholar API は 429、ScienceDirect/一部 Springer は 403 等で自動取得できず、参照拡大はしていない。
