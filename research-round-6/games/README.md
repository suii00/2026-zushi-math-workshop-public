# 第6巡　六山・補完値・素数円・二つの数列

| 問題 | 今回の試行 | 数学的に残る問い |
|---|---|---|
| 01 | 第2山の上限を5へ広げ、周期8・開始7・飽和幅6の局所再帰を照合。50,784個の実盤面で独立計算が一致した。候補の局所等式は箱30上で746件破れ、最初は (0,5,1,0,0,7) でマスク127対48。幅7にしても (0,5,1,15,0,18) で3対15。 | 第4山と第6山の差に応じた別の領域分割を試す。前巡の受理保留の主張とは別件。[検算](circular.log) |
| 03 | (a,256)、0≤a≤256 の全257対に補完値が存在する。最大は (187,256) の1,805。ストリーム形式の計算法と別表形式で、第三山上限4,096および2,048までの実行が全て一致。 | 例外 (3,4) の近傍を特徴付ける補題、または256を越える対の不成立判定。[全257証人](complements256.csv) |
| 09 | 101≤n≤150 の50例で、交換0回の基本円の素数辺をすべて維持し、xy−1 が周回する全辺で素数となる円順列を構成した。試し割りで全辺を検算。 | 任意のnで固定したパス成分を連結できる条件を証明する。[全50円順列](prime.log) |
| 11 | S(0,4) の第65,537項（添字65,536）は118,015,337。k=32,768の倍増で、欠番当たりの平均被覆度の差は 877034337558705/2167993718709104 で正。計画の64・128分割による下界は −721053766528/10423046724563 で目標607/9990に届かない。 | 最終ブロックで分割を細分し、点対の被覆度の誤差を抑える。[各分母・分子](stanley.log) |
| 12 | Van Eck数列の初めのN項の最小未出値が初めの2N項に現れるかを検算。100≤N≤100,000で125件破れ、最初はN=670・未出値53・初出添字1,485（0始まり）。 | 初出の遅延と、それ以前の距離53の等値対の間の出現数を比較する。[反例と集計](van.log) |

リポジトリ直下で再現できる。03の二つのCSVでは `b=256` の行を抜き、最初の3列を比較する。合成数・素数は通常の正の整数の素数判定に従う。

```sh
python3 -B research-round-6/games/circular_slice.py
c++ -O3 -std=c++17 research-round-4/games/complements_stream.cpp -o /tmp/zushi6-complements-stream
/tmp/zushi6-complements-stream 256 4096 > /tmp/zushi6-complements-stream.csv
c++ -O3 -std=c++17 research-round-4/games/complements.cpp -o /tmp/zushi6-complements
/tmp/zushi6-complements 256 2048 > /tmp/zushi6-complements.csv
python3 -B research-round-6/games/prime_swap.py
c++ -O3 -std=c++17 research-round-4/games/stanley_next.cpp -o /tmp/zushi6-stanley
/tmp/zushi6-stanley --next-dyadic
python3 -B research-round-6/games/van_deadline.py
```
