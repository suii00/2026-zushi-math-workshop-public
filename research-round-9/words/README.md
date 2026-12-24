# 第9巡　幅33の完全閉包・最短の符号化障害・多ランへの拡張

## 05　両固定点で幅33

幅32に対する計算に加え、65文字に達する将来窓を128ビットに拡張した。二つの幅33証書を生成し、キューの各文字の平行移動と期限の照合を別手段で計算する独立の検査器で、空への遷移がないことを全件確認した。第1は1,378,942,744状態、第2は324,053,637状態である。分岐キュー数は18,409,720、2,702,910。原典の無限固定点から有限グラフへ移す論証、数値・チェック項目・残る問いは引き渡しに記した。[原典との1頁照合](handoff.md)・[第1生成ログ](33a.log)・[第2生成ログ](33b.log)

幅33の両証書を保存物から独立に再展開し、C++で全層を再生した。その上で、全頂点での初期辺と、キュー長4以下に入るすべての遷移をLean 4.35.0と `leanchecker` でも検証した。具体的な2件の検査命題は公理への依存なし。再現には再生コマンドに `--kernel` を加える。[第1カーネルログ](33a-kernel.log)・[第2カーネルログ](33b-kernel.log)

`*.delta.gz` は分岐頂点ごとに昇順のキュー番号の差を可変長整数で格納し、gzipを重ねたもの。展開は両方とも元のASCII証書と全バイト一致した。

文献照合（2026年11月27日）。Bulteau–Jugé–Vialetteの定理は6文字アルファベットでの幅無制限の回避語の存在を示す。問題05の短報定理1は二つの指定4文字固定点の全因子を幅30で扱う。この二つの固定点に対する数値の出発点は短報の30と、当リポジトリの第6巡までの31である。[Bulteau–Jugé–Vialette](https://doi.org/10.1016/j.tcs.2022.10.028)・[短報定理1](https://zushi-math-workshop.hora-algebra.chatgpt.site/notes/shuffle-bounded-width.pdf)・[第6巡](../../research-round-6/shuffle/certificate.md)

| 証書 | 圧縮ファイルのSHA-256 | 展開後のSHA-256 |
|---|---|---|
| [第1](33a.delta.gz) | `5b638f0addeba4025cbd81254104515ade90761f9b70175044e3ccdc0842ba3b` | `fe42e319afd44839813b98d3ec8983a2455ed5d84ed57ea760598e1ec1e59c28` |
| [第2](33b.delta.gz) | `3148a1e3abdd2a72e2f68e8fb7397fd5a3f6c905fbe0ca55c166eccc4cdae9bb` | `e6098fde5874fa04bd40aecbf783a2c42f7d4dbdfbe18650f18ae6bb1ebc5db9` |

## 06　全長1〜3の対符号を遮る最短の接頭辞

各隣接対の像を3文字アルファベットの長さ1、2、3の任意の非空語とすると、選択肢は39個。全39¹²＝12,381,557,655,576,425,121割当が半長2以上のアーベル平方を生じ、初違反が最も遅く現れるのは出力69文字目だった。種語を先頭から35個の隣接対に切り詰めても、すでに全割当が失敗する。34個では条件を満たす出力47文字の証人がある。独立した再帰でこの語から対の像を復元し、全半語を文字通りソートして照合した。従って**この種語の接頭辞での最小障害は35辺・36文字**である。別実装でも新しい色を a,b,c の順で導入し、1文字ずつ生成して両半語の個数の差を更新した。35辺では255,103,557個の接頭辞状態をすべて調べ、生存符号は0件だった。[独立探索の実装](check_obstruction.cpp)・[独立計算](obstruction-independent.log)

異なる開始位置にもっと短い障害があるか、長さ4を許したときにこの36文字に符号が存在するかが次の問い。[全数結果](codes.log)・[接頭辞長の比較](short-code.log)・[具体的な34辺符号](short-code-check.log)・[Keränenの原典 §8](https://algebra.fi/keranen/ias2002/NewAbelianSquare-FreeDT0L-LanguagesOver4Letters.html)

## 07　両端を自由にした任意個の反復

a,b,s,t≥1、m≥3とし、二進語を
0ˢ(1ᵇ0ᵃ)ᵐ⁻¹1ᵇ0ᵗ とする。任意のmについて、この2m+1ランの語には相異なる**普通の平方**が ⌊n/4⌋+1 個以上ある。従ってアーベル平方についても同じ下界を得る。

P=a+b、S=min(s,a)、T=min(t,a)。両端をS,Tまで切り詰めた中心は周期P、長さ L=(m−1)P+b+S+T。普通の平方の半長 jP、j≥1、2jP≤L ごとに、最初の min(P,L−2jP+1) 個の開始位置を取る。周期内唯一の 0→1 の境が位相を決めるので、同じ長さで選んだ語は互いに異なる。jが違えば長さも違う。すべての語が両文字を含み、さらに単色の平方 U=⌊max(a,s,t)/2⌋+⌊b/2⌋ 個を重複なく加えられる。

m=3の場合は前巡の下界である。m=4では利用可能な混合平方数は P+min(P,max(0,b+S+T+1−P))。これとUの和が ⌊(3a+4b+s+t)/4⌋+1 以上になる算術部分はLeanで全称証明した。mを2増やすとLが2P増え、各 j を j+1 にずらした項数は元と完全に同じとなる。新たなj=1はP個で、Uは変わらない。全長の増加も2Pで、⌊n/4⌋+1 の増分はP以下。二つの基底から全m≥3に従う。計算で5,000例の全開始・全長を独立に枚挙した。前巡のm=3には実際の文字列のLean定理がある。一般のmについては上記の構成証明に加え、基底と漸化式からすべてのmで目標個数を達成することをLean定理 `EndRuns.all_run_bounds` で帰納的に証明し、`leanchecker` で再検査した。次は、内部で一つのラン長が変わり中心の周期性が途切れたときに、両側の窓から異なる平方が何個残るかを調べる。[算術補題](MoreRuns.lean)・[Leanログ](bounds.log)・[5,000語の照合](rotation.log)・[公開短報 定理1](https://zushi-math-workshop.hora-algebra.chatgpt.site/notes/six-runs-abelian-squares.pdf)

## 08　4世代を通る鎖

第9反復の周期4,096〜4,108の全親から、第10、11、12反復へと持ち上げる。前巡の4方向 (1,−7),(7,2),(7,3),(8,3) の3回に共通な最小半径は順に **429, 1,300, 1,113, 225**。それぞれの親・途中の証人をすべて選び直せる条件で存在判定を行い、二分探索で最小値を求めた。第12反復の証人の周期は異なる方向で146,718、156,479、141,548、150,315。陽性例の全ブロックの文字を直接数え、四端点の最大ずれも再計算して一致した。固定半径で任意の反復まで続くかは未判定。方向ごとの最小半径で許される中間親の選択を分類するのが次の一手。[全経路](radii.log)・[独立検査](route-check.log)・[元の問い §3](https://arxiv.org/pdf/1507.02581#page=5)

## 再現

第7巡で作った `/tmp/zushi-code`、`/tmp/zushi-radius` と、前巡で作った `FreeEnds.olean` を含む `LEAN_PATH` を使う。[第7巡](../../research-round-7/words/README.md)・[第8巡](../../research-round-8/words/README.md)

```sh
python3 -B research-round-7/words/replay_width.py 33a
python3 -B research-round-7/words/replay_width.py 33b
/tmp/zushi-code all 0 84 0
python3 -B research-round-9/words/short_code.py /tmp/zushi-code
python3 -B research-round-9/words/verify_prefix.py
c++ -O3 -std=c++17 research-round-9/words/check_obstruction.cpp -o /tmp/zushi-obstruction
/tmp/zushi-obstruction
lean research-round-9/words/MoreRuns.lean
python3 -B research-round-7/words/rotation_test.py 9
while read -r d e rest; do /tmp/zushi-radius "$d" "$e" 3 2048; done < research-round-9/words/radii.log
python3 -B research-round-7/words/check_routes.py 9
```

証書の再生成時は、`width32.cpp` の一時コピーに `patch /tmp/width33.cpp research-round-9/words/width33.patch` を適用してC++17でコンパイルする。コマンド引数は正規化グラフ、幅33、出力証書の順。グラフは `research-round-1/05-08/width_graph.py` の第1引数を1または2として再生成する。
