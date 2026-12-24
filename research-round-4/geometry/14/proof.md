# 14　三端子で接合した平面グラフの辺ラベル

Status — NOT YET. Araújo らの Problem 34 は最短閉路長が5以上のあらゆる平面グラフについて良いラベルの存在を問う。二つの13頂点パッチを接合するこの族には反例がなかった。[原論文 Problem 34](https://www-sop.inria.fr/members/Frederic.Giroire/publis/2012-DAM-good-edge-labeling.pdf#page=11)・[元のパッチと良いラベルの定義に沿う検査](../../../research-round-2/geometry-graphs/join.py)

同じ円板パッチを二枚用意し、一方の境界上の6端子から3点を順序なしで、他方から3点を順に選び、対応する点を同一視。重なる辺は一本にまとめる。三点の巡回順は鏡映を許せば常に合わせられるので、二枚を球面上の両側に描け、全例が平面的である。$\binom63\cdot6\cdot5\cdot4=2400$ 件の最短閉路長は3が1760件、4が504件、5が136件。向きを区別して数え、同型の重複は許した。

最短閉路長5の全136件（全て23頂点、34辺が72件、35辺が64件）でパッチ内外の辺順序を固定せず、相異なる辺順位を一組ずつ得た。各順序を別実装に渡し、各始点から単純増加道を全列挙して同じ終点に二度達しないことを確認した。順位が相異なるため、この検査で非減少単純道の一意性が確認できる。次はパッチ自体を替え、マッチングの辺の除去による分割がない平面候補に絞ってラベルを調べる。[136件の証人](../ranks14.tsv)・[探索](../order14.cpp)・[全数検査](../joins14.py)

証人の再生成は次で行う。各行の先頭6個が端子、残りがラベルの昇順に並べた辺の番号である。

```sh
c++ -O3 -std=c++17 research-round-4/geometry/order14.cpp -o /tmp/zushi-order14
python3 -B research-round-4/geometry/joins14.py --graphs | /tmp/zushi-order14 > /tmp/zushi-ranks14.tsv
cmp /tmp/zushi-ranks14.tsv research-round-4/geometry/ranks14.tsv
```
