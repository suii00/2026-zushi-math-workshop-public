# 問題13の原典の問いへの解答：辺の削除は fool's solitaire 数をいくらでも下げる

2026-12-02。等級Aの候補。受理は依頼者が原典との対応を確認した時点で記録する。

## 原典の問い

Beeler–Rodriguez, *Fool's solitaire on graphs*, Involve 5 (2012) 473–480, §5 Open problems (p. 479)。グラフは連結と仮定されている。[原論文](https://msp.org/involve/2012/5-4/involve-v5-n4-p08-s.pdf)

> (i) How much can edge deletion lower the fool's solitaire number?
>
> (ii) Let ED(n) be the number of nonisomorphic graphs with n vertices such that edge deletion lowers the fool's solitaire number. If n is large enough, does ED(n) = 0? Let i(n) be the number of nonisomorphic graphs with n vertices. What can be said about lim ED(n)/i(n)?

原論文の例は6頂点以下の3個で、どれも下がる幅は1。問題13の出典である REGS ページにも Question 3 として同じ趣旨の問いがある。[REGS](https://dwest.web.illinois.edu/regs/foolsol.html)

## 答え

| 問い | 答え | 定理 |
|---|---|---|
| (i) | いくらでも下がる | 任意の整数 $k\ge1$ に対し、連結グラフ $G$ と辺 $e$ で、$G-e$ が木であり $\mathrm{Fs}(G)-\mathrm{Fs}(G-e)\ge k$ となるものが存在する。頂点数は $21k+57$ 以下で足りる。 |
| (ii) 前半 | No。ただし既知の定理からの直接の帰結 | 全ての $n\ge4$ で $\mathrm{ED}(n)\ge1$。原論文の定理3.3（$\mathrm{Fs}(K_{2,n-2})=n-3$）に、2頂点側へ辺を足して一手跳ぶ観察を加えるだけで出る。 |
| (ii) 後半 | $\lim \mathrm{ED}(n)/i(n)=0$ | 連結度が独立数の2倍+2以上なら $\mathrm{Fs}=\alpha$、という補題（Chvátal–Erdős の定理を使う）と、ランダムグラフの評価、Burnside の補題による。証明は Astra、独立査読は Sol で判定 PROVED。[証明と査読の記録](density.md) |

主結果は (i) と (ii) 後半。(i) は2023年のサーベイまで「減少幅1の例しか知られていない」とされていた。これで原論文 §5 の辺削除に関する問いは三つとも答えが付いた。

## 構成

三角形 $a,b,d$ を取る。$a$ と $b$ にそれぞれ $m$ 個の枝をつなぎ、各枝に2枚以上の葉を付ける。葉の総数を $L$ とする。消す辺は $e=ab$。

- **辺 $ab$ があるとき** $\mathrm{Fs}(G)=\alpha(G)=L+1$。$a$ 側の枝が $a$ を越えて $b$ へ、$b$ 側の枝が $b$ を越えて $a$ へ、と交互に跳ぶ。毎手で辺 $ab$ を使い、枝を1個ずつ損失なく片付けられる。
- **辺 $ab$ を消すと** $\mathrm{Fs}(G-ab)\le L+(24-2m)/7$。枝を片付けるたびに幹 $a,b,d$ のどれかに駒が溜まり、それを空にする跳躍は必ず余分な駒を失う。跳躍を7種類に分け、出入りの回数を数えると $7P\le7L+24-2m$ が出る。

差は $(2m-17)/7$ 以上。独立数は辺の削除で $L+1$ から $L+2$ に増えるのに、fool's solitaire 数は減る。

[定理と証明の全文](edge-deletion.md)

## 検証

| 種類 | 内容 |
|---|---|
| 証明 | 上界は全ての対局に対する数え上げ。下界は明示した手順。どちらも全ての $m$ と葉数に対して成り立つ。 |
| 計算（発見と点検） | ラベル付きグラフの全探索、対称性でまとめた全探索、葉数が不揃いな14例が互いに一致し、証明した上界を満たす。葉2枚ずつのとき差は $m=1,\dots,12$ で $0,1,2,2,3,4,4,5,6,6,7,8$。 |
| 不等式の点検 | ランダムな6万局で途中の不等式 (a)〜(e)、(A)、(B) が全て成立。 |
| 独立査読（GPT-6.2-Astra） | 主張と証明だけを渡して誤りを探させた。判定は PROVED。跳躍の型の列挙、各不等式、量化、原典の ED(n) との対応を確認し、別実装で5例を再計算。指摘は計算表の文言1件で反映済み。[全文](astra-review.md) |
| 独立計算（GPT-6.2-Sol） | 結論を伏せて13例を計算させ、全て一致。[全文](sol-independent.md) |

再現コマンド（`research-round-13/` で）：

```sh
g++ -O2 -std=c++17 -o fs_direct fs_direct.cpp && ./fs_direct 3 2 1 && ./fs_direct 3 2 0
g++ -O2 -std=c++17 -o fs_family fs_family.cpp && ./fs_family 12 2 0
g++ -O2 -std=c++17 -o fs_general fs_general.cpp && ./fs_general 3 2 3 2 3 2 2
python3 -B check_inequalities.py 60000
```

## 問題10の成果と比べた位置づけ

問題10の論文と同じ型である。本題（独立数の半分の下界）は未解決のまま、同じ原典に明記された脇の問いに全称の定理で答える。鍵は、1本の辺を毎手で使う掃除の手順を先に設計し、その辺を消したときに残る跳躍を有限種類に分類して線形の不等式に落とすこと。

## 残る確認と原稿化までの作業

- 既報の調査（2026-12-02）。de Wiljes–Kreh の2023年のサーベイ §7.1 は (i)(ii) を未解決として再掲し、減少幅1の例しか知られていないと書く（調査範囲は2021年12月まで）。Beeler の2015・2017年の講演資料ほか7文献にも解答はなかった。修士論文2本と Beeler–Gray (2016) の全文、2022年以降の未索引の文献は未確認。[文献ごとの確認箇所](sol-independent.md)
- Sol が返した別証明の概略（差 $\lceil(m-1)/3\rceil-1$ 以上、$n\ge33$）の検証。通れば定数が改善する。
- 定数の改善。計算では差は $\lceil2(m-1)/3\rceil$（葉2枚ずつ）で、証明した $(2m-17)/7$ より大きい。最小例は15頂点で差1、21頂点で差2。
- 辺の削除で fool's solitaire 数が上がる幅は未着手。
- TeX 原稿は未作成（この環境に TeX がない）。
