# 第15巡の研究記録

## 第15巡　2026年12月7日

この巡は第14巡の記録から再開し、問題01〜09・11〜16の15問で新しい試行を行った。全問の結果と次の一手は [NOTES.md](../NOTES.md) の第15巡に記した。

| 対象 | 証明、証書、再現手順 |
|---|---|
| 01・03・09・11・12 | [ゲームと整数列](games/README.md) |
| 02 | [四山Gale Nim](gale/README.md) |
| 04 | [パス付き減算Nim](pass/README.md) |
| 05〜08 | [語の問題](words/README.md) |
| 13〜16 | [幾何・グラフ](geometry/README.md) |

等級Aでは、パス付き減算Nimの明記された予想3の反例を、終局の規約ごとに検証した。等級Bでは、二つの固定点のうち第2固定点について公表されたFIFO排除幅30、前巡の排除幅34を35へ更新した。幅35の全層をC++で再生し、低層をLeanでも確認した。[04の原典照合・独立査読](pass/independent-review.md)・[05の1ページ](words/handoff-05.md)・[05の査読](words/review-05.md)・[05の独立再生](words/35b-independent-replay.log)

原稿候補は04の終局規約と正確な閾値、07の7ランの個数式と欠陥位置の下界、13の辺削除定理の拡張、15の配置の部分定理である。原稿化までに残る作業は各要約に記した。[問題04](pass/handoff.md)・[問題07](words/handoff-07.md)・[07の独立査読](words/review-07.md)・[問題13](geometry/handoff-13.md)・[問題15](geometry/handoff-15.md)・[Hexagon Mathの投稿方針](https://hexagonmath.org/about)

Fableで04の奇数減算族を点検した。Open Math OSの既存査読は定期実行中のCodex内ブラウザ接続を試みたものの、現在の状態を確認できなかった。[外部照合](consultation/README.md)

## 第15巡 検証済み数学的結果と再現手順（2026-12-05）

対象は問題01〜09・11〜16の15問（問題10は対象外）。本ディレクトリには**独立に検証された数学的結果、Lean 4 カーネル証明、再現スクリプト・実行ログのみ**を収録する。

### Lean 4 カーネル証明（`sorry` なし・`native_decide` なし・標準論理公理のみ）

2026年12月24日の再検査では5ファイルを Lean 4.36.0 で実行した。下表はその際の `#print axioms` の結果。

| 問題 | ファイル | 証明した定理 | 依存公理 |
|---|---|---|---|
| 01 | [Problem01_DoublingConverse.lean](lean/Problem01_DoublingConverse.lean) | `doubling_converse_refuted`（$E=\{03,13,04,14,24,05,15,35\}$ の非有界 `Fin 6 → Nat` 上で $2\mathbf{1}\in P \land \mathbf{1}\notin P$） | `[propext, Quot.sound]` |
| 02 | [Problem02_Gale3Grundy.lean](lean/Problem02_Gale3Grundy.lean) | `gale3_one`（$G(1,b,c)=b\oplus c$）、`gale3_pair_one`（$G(a,a,1)=0$）、`gale3_pair_ge2`（$G(a,a,c)=c$, $a,c\ge 2$） | `[propext, Quot.sound]` |
| 04 | [Problem04_LMMConj3Unified.lean](lean/Problem04_LMMConj3Unified.lean) | `lmm_conj3_scaled_fails`・`lmm_conj3_scaled_holds`（全 $a,n,d\ge 1$ の $S=\{a,(2n+1)a,(2n+2d+1)a\}$ 統一閉形式とパスなし再帰の必要十分条件） | `[propext, Classical.choice, Quot.sound]` |
| 07 | [Problem07_ThreeAMinimizers.lean](lean/Problem07_ThreeAMinimizers.lean) | `non_contig_3a_gt_min`（全 $n\ge 8$ の非連続配置で算術式 `total3aClean` が厳密に $\lfloor(n-2)/4\rfloor+1$ を超える） | `[propext, Classical.choice, Quot.sound]` |
| 14 | [Problem14_GoodEdgeLabeling.lean](lean/Problem14_GoodEdgeLabeling.lean) | `g10_meta`, `g11_meta`, `g10_unique_increasing_walks`, `g11_unique_increasing_walks`（$f(10)\ge 16$, $f(11)\ge 18$ の単調増加歩道一意性） | `[propext, Classical.choice, Quot.sound]`（`meta` は公理なし） |

### 15問の検証済み成果・再現コマンド

| 問 | 検証済み結果の要点（客観範囲・既報照合付き） | スクリプト・ログ |
|---|---|---|
| 01 | ES (1996) Q9.1 converse / Horrocks (2010) Q29 の**kernel-only Lean 4 証明**を完成。さらに全単純グラフ（**連結・非連結とも**）で $\{0,1\}^n$ 上の全探索を行い、$n\le 5$（全52同型類、$n=5$ は $\{0,1,2\}^5$ 上も0）と $n=6, m\le 7$（全78同型類）に反例0、$n=6, m=8$（全24同型類：連結22・非連結2）中に**ちょうど2個**（いずれも連結・葉あり・唯一違反 `111111`）と最小性を確定（1次元グラフ複体・$\{0,1\}^n$ の範囲）。 | [p01_minimality_all6.py](games/p01_minimality_all6.py) ・ [log](games/p01_minimality_all6.log) ・ [Lean](lean/Problem01_DoublingConverse.lean) |
| 02 | 3山 Gale's Nim（1山以下で終局）の2補題 $G(1,b,c)=b\oplus c$・$G(a,a,c)=c\ (a,c\ge 2)$ を Lean 4 証明し、$a,b,c\le 35$ の直接 mex 計算および第4巡 `RowArray31.lean` の1,396項目と100%照合（単独新規性はなく構造補題）。 | [p02_cross_check_row31.py](games/p02_cross_check_row31.py) ・ [log](games/p02_cross_check_row31.log) ・ [Lean](lean/Problem02_Gale3Grundy.lean) |
| 03 | Larsson & Rubinstein-Salzedo (`arXiv:1509.08527`, IJGT 2018) Theorem 19 の証明欠陥（`BB-3`/`BB-4`・`(3,3,5;2)`族外遷移・`(0,1,2;6)\in N`）を修復する6族同時帰納証明 `{E_1,E_2,E_3,K,V,U,B,D}` を Open Math OS（`03-global-fibonacci-nim-udk8`, `PROVED #2`, 5提出採用）で完了。独立DP（$n\le 150, r\ge 2$, 8,304状態, 0誤り）と Zeckendorf 分割（$c\le 20{,}000$）をローカル再検算（Lean 形式化は未実施）。 | [p03_verify_6family_dp.py](games/p03_verify_6family_dp.py) ・ [log](games/p03_verify_6family_dp.log) |
| 04 | Larsson–Manabe–Miyadera (`arXiv:2605.14321v1`) Conjecture 3(b)/(iii) の統一族 $S=\{a,(2n+1)a,(2n+2d+1)a\}$ に対し、全 $a,n,d\ge 1$ の厳密閉形式と、全 $x\ge(2n+2d+2)a$ でパスなし再帰が成立 $\iff \neg(n=d \land \lfloor x/a\rfloor = 4d+2)$ を Lean 4 カーネル証明。第11巡原典PDF抽出（$x\ge a(2n+5)+1$）の範囲で Conjecture 3(iii)（$d=2$）は $n=2, x\in[10a,11a-1]$ のみ破綻し全 $n\ne 2$ で成立、3(b)（$d=1$）は $n=1, x\in[6a,7a-1]$ のみ破綻し全 $n\ge 2$ で成立（直接PDF本文での 3(iii) $n$ 域再照合と 3(a) 式(35) は未完）。 | [p04_verify_lmm3_unified.py](games/p04_verify_lmm3_unified.py) ・ [log](games/p04_verify_lmm3_unified.log) ・ [Lean](lean/Problem04_LMMConj3Unified.lean) |
| 05 | 第11巡定理 D05（$k=4$ の十分長い shuffle square 回避）に対し、浮動小数点・`exp`/`log` を一切使わない**純有理数 Weierstrass-LLL 証明**で明示閾値 **$N(4)=46$**（$c=1/20, \theta=451/500, q=4353/5000$）を確定。あわせて $|S_3(n)|=3,15,93,621,4425\ (n=1..5)$ の厳密計数と $k=3$ 半長 $\ge 2,3$ 回避長60プローブを確認。 | [p05_rational_lll_N46.py](words/p05_rational_lll_N46.py) ・ [log](words/p05_rational_lll_N46.log) |
| 06 | Keränen 85文字種語（84辺・12隣接対）上の長さ2 Parikh 符号のうち、ブロック整列 period$\ge 2$ アーベル平方を回避するものは $S_3$ 対称性を除き**7個**しか残らず、全112通りの具体語順すべてが種語上の奇数オフセット切断で破綻する構造障害を確定。また Rao 未決3値集合 $\{0,1,2\}, \{0,1,3\}$ 双方で反復探索により長さ600の加法的立方回避語を独立検証。 | [p06_keranen_parikh_obstruction.py](words/p06_keranen_parikh_obstruction.py) ・ [log](words/p06_keranen_parikh_obstruction.log) |
| 07 | (a) `a` を3個含む二進語の最小化。長さ6・7で定理8(b) の列挙から漏れた語は[同論文の表2](https://arxiv.org/pdf/2604.23188#page=4)に既載。$n\ge 8$ で非連続配置を排除するための下界式の算術を Lean で検証。語の因子数と下界式をつなぐ部分は形式化の対象外。(b) Fici–Saarela (2014) Conj 4（$\lvert w\rvert>4$ のASM語は自明平方のみ）を $n=5..19$ 全探索で反例0確認。 | [p07_3a_verify.py](words/p07_3a_verify.py) ・ [log](words/p07_3a_verify.log) ・ [p07_asm19.cpp](words/p07_asm19.cpp) ・ [log](words/p07_asm19.log) ・ [Lean](lean/Problem07_ThreeAMinimizers.lean) |
| 08 | Dekking 遷移行列 $M=[[2,0,1],[1,2,0],[1,1,2]]$ の厳密スペクトル（$\lambda_1=2+\rho\approx 3.3247$, $\lvert\lambda_{2,3}\rvert=\sqrt{4-2\rho+\rho^{-1}}\approx 1.4510>1$ の**非 Pisot 性**）と1段持上げの厳密ずれ法則 $\Delta L'=\alpha e$, $\Delta\pi'=\alpha(d^2-de+e^2)$（$(d,e)\ne(0,0)$ ではずれの符号は $\alpha$ と同じ） を証明し、第10巡の `(8,3)`, `(1,-7)` 第9→10反復実データと完全一致確認。 | [p08_dekking_spectral_drift.py](words/p08_dekking_spectral_drift.py) ・ [log](words/p08_dekking_spectral_drift.log) |
| 09 | Sun (`arXiv:1309.1679v9`) Conjecture 3.9 の全偶数 $n\ge 6$ に対し、$n\ge 10$ で高々5種の隣接和のみを使う初等閉形式構成を与え、全2,498件（$n\in[6,5000]$ 偶数）で検算完了（**注記**：ProofXiv に OEIS A228886 の検証済み証明が既載のため新規性は主張しない）。 | [p09_sun39_even_5sum.py](nt/p09_sun39_even_5sum.py) ・ [log](nt/p09_sun39_even_5sum.log) |
| 11 | 全 $N\in[3,36]$ に対する 3-AP-free modular set を完全列挙（計170個：$N=3,9,10,27..34$ にのみ存在し、$11..26$ は16連続で0個）。全170個が $\lvert A\rvert\in\{2,4,8\}$ かつ $N\ge s_m$ を満たし、Moy–Rolnick Conj 7.1 の $N<s_m$ 反例は $N\le 36$ に存在しないことを確認（$N\le 15$ は独立 Python 実装で全件一致）。 | [p11_modular_n36.cpp](nt/p11_modular_n36.cpp) ・ [log](nt/p11_modular_n36.log) ・ [p11_py_crosscheck.py](nt/p11_py_crosscheck.py) ・ [log](nt/p11_py_crosscheck.log) |
| 12 | OEIS A352641（mod $n$ Van Eck）を $n\le 300$・最大2,500万ステップまで検証し、$n=1,3,4$ 以外の全297個が定数1へ収束することを確認。$n=1,3,4$ の状態の前周期・状態周期・出力周期・循環節（`1/1/1/[0]`, `6/21/7/[2,2,1,0,1,2,1]`, `42/28/7/[3,1,3,2,2,1,0]`）。法1の出力は初項から0で、出力の最小前周期は0。$n\le 30$ を独立 Python 実装で再検算。 | [p12_a352641_n300.cpp](nt/p12_a352641_n300.cpp) ・ [log](nt/p12_a352641_n300.log) ・ [p12_cycles_py.py](nt/p12_cycles_py.py) ・ [log](nt/p12_cycles_py.log) |
| 13 | (a) Loeb–Wise (2015) 照合：$K_{2,b}+e=K_2\vee\overline{K_b}$ から `DROP=1` は既知定理の組合せで出る。(b) 新3変数無限族 $G_{p,q,r}=T_{p,q,r}+(1,2)$（$p,q,r\ge 2, n=p+q+r+4$；$T_{p,q,r}$ は Beeler–Walvoort 2015 型の直径4木）で $\alpha=p+q+r+1$, $F(G)=p+q+r+1$（2手終局）, $F(T)=p+q+r-1$（二部木4跳躍下界＋4手終局）により**単一辺削除 `DROP=2`（$\alpha$ 不変・Loeb–Wise join 外）** を証明・検算（同型類計数から $ED(n)\ge\lfloor(n-8)^2/4\rfloor$；非有界性は[第13巡](../research-round-13/edge-deletion-exact.md)で証明済み、[同巡内の拡張](geometry/handoff-13.md)で幅 $k$ を $9k+3$ 頂点で実現）。 | [p13_drop2_verify.py](graphs_geo/p13_drop2_verify.py) ・ [log](graphs_geo/p13_drop2_verify.log) |
| 14 | **MMP (2013) §3 の最小反例次数を確定**：(a) $1\le n\le 8$ では MMP 上界 $\lfloor(n/2)\log_2 n\rfloor$ と下界 $b(n)$ が一致するため $f(n)=b(n)$。(b) $n=9$（$b(9)=13$, 上界14）：$\{C_3,K_{2,3}\}$-free な (9v, 14e) グラフは代数的に必ず $\Delta=4$ となり、独立2実装（C++ と Python）で全列挙すると同型を除きちょうど3個で、3個すべてが長さ$\le 5$閉路のみで BAD（Python 非巡回向き探索木 193/314/459 節）。よって $f(9)=13=b(9)$ であり **$n=10$ が $f(n)>b(n)$ となる厳密な最小次数**。(c) $f(11)\ge 18>17=b(11)$ の4証人を発見し、全順序対DFS・全134閉路検査および **Lean 4 カーネル証明**で検証（$n=9$ の `nauty` 照合・DRAT/Lean 化および MMP 全被引用網羅は残課題）。 | [p14_n9_exact.cpp](graphs_geo/p14_n9_exact.cpp) ・ [log](graphs_geo/p14_n9_exact.log) ・ [p14_n9_and_f11_verify.py](graphs_geo/p14_n9_and_f11_verify.py) ・ [log](graphs_geo/p14_n9_and_f11_verify.log) ・ [Lean](lean/Problem14_GoodEdgeLabeling.lean) |
| 15 | 21点 `min_imbalance=2` 配置の24共線式の厳密 $\mathbb{Q}$-ヤコビアン階数24を確認し、全18本の豊富直線（5点直線3本は片側点差 `(7,9)`、3点直線15本は `(8,10)`、全て imbalance 2）のいずれか1本を任意の1点の微小法線摂動で崩すと、**18/18 全てで直ちに `min_imbalance <= 1` へ低下**する局所剛性障害を確認。 | [p15_rigidity_18lines.py](graphs_geo/p15_rigidity_18lines.py) ・ [log](graphs_geo/p15_rigidity_18lines.log) |
| 16 | 第11巡で撤回されていた凸単純多角形 DCT 共通展開の不存在証明を、Open Math OS（`16-akiyama-demaine-korman-s6wb`, `PROVED #2`, 独立査読3件 `no gap found`）で Lemma 12/13/15 非依存の等辺凸六角形帰着として完全決着。中心三角形角度恒等式を乱択1,000例（最大誤差 $1.78\times 10^{-15}$）でローカル再検算。書誌訂正：原論文は Arseneva–Demaine–Kamata–Uehara (CCCG 2022)（Akiyama–Demaine–Korman–Uehara ではない）；Demaine–Kamata (`arXiv:2612.05415v1` §7, Open Math OS 照合報告) に非凸版一般結果があるため**新規性は主張しない**。 | [p16_hexagon_verify.py](graphs_geo/p16_hexagon_verify.py) ・ [log](graphs_geo/p16_hexagon_verify.log) |
