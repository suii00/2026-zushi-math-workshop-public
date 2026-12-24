# 第7巡　探索範囲を広げる

| 問題 | 得られた結果 | 次に調べること |
|---|---|---|
| 01 | Circular Nim の局面 (a,b,c,u,e,v) で a,c≤1、b≤5、e≤3、u,v≤70 を計算。対角周期8は (1,5,1,62,3,62) で破れ、両可変山を8増やすと7ビットのラベルが60から24に変わる。どちらも必勝であり、反証対象はラベルの等式である。[ログ](diagonal.log) | 有界な4山を固定し、各行の周期を別々に探す。 |
| 03 | Global Fibonacci Nim の全 0≤a≤b、257≤b≤320 の18,528対に初手無制限の必敗補完値が存在した。二つのDPが第三山4,096までで一致。最大は (304,312) の3,183。[証人全件](complements-257-320.txt.gz)・[照合](complements.log) | 必敗三つ組から大きい座標を含む対に証人を移せるか。 |
| 09 | 101≤n≤150 の前巡の50個の円をそれぞれ n+2 へ延長した。順向きの旧辺 (a,b),(c,d) を切り、一方の区間を反転し、新頂点 x,y を a–x–c、b–y–d としてつなぐ。条件は4本の新辺の積から1を引いた値がすべて素数であること。得られた1,708個の延長すべての円を試し割りで再検算した。[ログ](prime.log) | この操作を同じ円から繰り返せる長さを調べる。 |
| 11 | Stanley数列 S(0,4) の k=32,768 と 2k で、旧側128・新側256ブロックの格子評価が被覆度増分の下界 18,310,953,006,912 / 135,499,607,419,319 を与え、基準607/9990を超えた。旧64・新128では下界が負。[計算](grid.py)・[値](stanley.log) | 各二冪で基準に達する最小の二冪分割数を求める。 |
| 12 | Van Eck数列の最初のN項で最小の未出値が最初の2N項でも欠ける場合を100≤N≤1,000,000で全検査。N=670〜742（値53）、3,735〜3,786（値127）の125件。初出添字の最大記録だけが最小未出値の交代を起こすため、その区間全体を照合できる。[ログ](van.log) | 二つの遅延で、同じ値の間隔が次項にならなかった理由を数える。 |

再現時はリポジトリ直下から次を実行する。数列データとCSVは第8・9巡でも使う。03の探索上限は、補完値を見つけたときの存在証人を得るためのもの。

```sh
python3 -B research-round-7/games/diagonal.py 5 70 8
c++ -O3 -std=c++17 research-round-4/games/complements_stream.cpp -o /tmp/zushi789-stream
c++ -O3 -std=c++17 research-round-4/games/complements.cpp -o /tmp/zushi789-direct
/tmp/zushi789-stream 320 4096 > /tmp/zushi789-complements.csv
/tmp/zushi789-direct 320 4096 > /tmp/zushi789-direct.csv
python3 -B research-round-7/games/complements_extension.py /tmp/zushi789-complements.csv /tmp/zushi789-direct.csv
python3 -B research-round-7/games/extend_circle.py
c++ -O3 -std=c++17 research-round-4/games/stanley_next.cpp -o /tmp/zushi789-stanley
/tmp/zushi789-stanley --terms > /tmp/zushi789-stanley.txt
python3 -B research-round-7/games/grid.py /tmp/zushi789-stanley.txt
python3 -B research-round-7/games/mex_records.py 1000000
```

各原問と文献は[研究計画の原典対照表](../../RESEARCH_PLAN.md)にまとめた。
