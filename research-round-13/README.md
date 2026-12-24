# 第13巡：原典に明記された問いへの全称定理

2026-12-02。対象は問題01〜09・11〜16。問題10の論文（一様線形上界の不存在）を見本に、本題ではなく原典に明記された脇の問いを狙った。

## 得た成果：問題13

Beeler–Rodriguez (2012) §5 の未解決問題 (i) "How much can edge deletion lower the fool's solitaire number?" と (ii) "If n is large enough, does ED(n) = 0?" に答えた。

- (i) 任意の $k\ge1$ に対し、連結グラフ $G$ と辺 $e$ で、$G-e$ が木であり $\mathrm{Fs}(G)-\mathrm{Fs}(G-e)\ge k$ となるものがある。
- (ii) 前半への答えは No。全ての $n\ge4$ で $\mathrm{ED}(n)\ge1$ だが、これは原論文の定理3.3から一手で出る。後半は $\lim\mathrm{ED}(n)/i(n)=0$（証明は Astra、査読は Sol で PROVED、[density.md](density.md)）。

主結果は (i) と (ii) 後半。

[1ページの引き渡し](handoff.md)・[定理と証明](edge-deletion.md)・[Astra の査読](astra-review.md)・[Sol の独立計算と文献確認](sol-independent.md)

## 標的の選び方

| 調べた問い | 結果 |
|---|---|
| 問題07 原論文の Conjecture 4（ちょうど ⌊n/4⌋ 個なら全て自明な平方）と Conjecture 13（文字数別の下界） | $n\le22$ の全二進語で、$n=4$ の `0101` 以外に反例なし。反証の標的にならない。[`minsq.cpp`](minsq.cpp) |
| 問題13 REGS Question 3 と原論文 §5 (i)(ii) | 7頂点以下の全連結グラフでは差は最大1。葉つきの枝を三角形にぶら下げた族で差が非有界になることを証明。[`fs_small.cpp`](fs_small.cpp) |

問題10の考察から取った方針は3点。本題でなく明記された脇の問いを選ぶ。難所を先に指定して線形化する（ここでは「辺 $ab$ を毎手で使う掃除の手順」を先に決め、辺を消した木の跳躍を7種類に分類して線形不等式にした）。量化を正直に書く。

## ファイル

| ファイル | 内容 |
|---|---|
| `fs_direct.cpp`, `fs_family.cpp`, `fs_general.cpp` | 族の $\mathrm{Fs}$ の全探索（直接、対称性つき、葉数指定） |
| `fs_small.cpp` | 4〜7頂点の全連結グラフと全ての非橋辺 |
| `check_inequalities.py` | 証明の途中の不等式をランダムな対局で点検 |
| `*.log` | 上の実行結果 |
| `gpt-inventory.md` | Astra による15問の脇の問いの棚卸しと、(ii) の議論の原文 |
| `density.md`, `sol-review-density.md` | (ii) 後半の証明と独立査読 |
