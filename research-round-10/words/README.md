# 第10巡　問題05〜08

## 05　第2固定点に幅34の証書

置換長37の第2固定点のどの非空因子も幅34以下のFIFO証拠を持たない。公開短報の幅30、前巡の幅33からの更新を、この固定点についてのB候補とする。長さ161の文脈グラフ、先読み67文字、7分岐に保存した4,168,200キューを用い、独立C++検査器で478,174,267状態・676,554,675遷移を全検査した。第2固定点の幅33証書の全2,702,910キューは今回の証書にも現れる。追加1,465,290件のうち長さ34は8,134件にとどまり、最短は長さ11。頂点541の370,595件が最大。幅を上げると、新たな長いキューを経て短いキューへ戻る経路や、従来の期限で弾かれた経路も検討対象になる。各増分の経路の分類が次の課題。[1ページ要約](handoff.pdf)・[原典・論証・再現](handoff.md)・[独立AI査読](review-05.md)・[キュー増分](width-growth.log)

証書のSHA-256は圧縮時 `7d40f99dbb8a3e1a3505b501f24f11df5de023ae9b51fd4fedd00aba23c96a50`、展開後 `8cc96bc2dbdc8a42c87007e5bb458a777f2554cb1caf761f55e75b79c971b37f`。Lean 4.36.0により全初期辺と長さ4以下への遷移も検査した。[保存証書](34b.delta.gz)・[C++・Lean・leancheckerのログ](34b-kernel.log)・[独立再生ログ](34b-independent.log)

置換長35の第1固定点も幅34を試した。sweep 0〜11が終了し、分岐キュー60,704,646件（幅33の確定数18,409,720件の約3.3倍）に到達。最終サンプルは壁時計9分12秒、RSS 2,081,952 KiB。ここで処理を終了した。生成器が証書を出力するのは閉包完了時で、中間キューのファイルはない。再計算は下記の第1固定点のコマンドで初期辺から行う。この固定点の証書による確定幅は33。[未完了の全sweepログ](34a.log)・[第2の完了ログ](34b.log)

## 06　Keränen種語上の隣接対符号に長さ4を許す

前巡の34辺証人で使った12個の対画像から任意の5個までを、3文字アルファベットの長さ1〜4の任意の非空語に置き換えた。各対画像には元と異なる119通りがある。対象は合計18,999,556,948,338割当。初めて現れる対で画像を選び、半長2以上のアーベル平方ができた枝を即座に打ち切った。5変更以内では808,191,131個の接頭辞状態を検査し、どの割当も35辺には達しなかった。34辺の元証人が下界を与えるので最長は34辺。したがって35辺を通る解があれば、元証人およびその全体的な色置換のどれからも6画像以上を変更する必要がある。この結果は指定された種語の先頭35辺についてである。[探索ソース](four_edit.cpp)・[全6段階のログ](edits.log)・[前巡の証人](../../research-round-9/words/short-code-check.log)

12画像を全て自由にした補助的な探索は、壁時計9分21秒のサンプル時点で生存例も全数結果も得られず終了。チェックポイントはない。次は第6画像を許す層を初出対の画像別に分けて調べる。[条件と停止記録](four.log)

## 07　中央の1文字挿入でアーベル平方が線形個消える

$a\ge2,d\ge3$ とし、$01\,0^a\,1^d\,0^a\,10$ の相異なるアーベル平方をすべて分類した。単色平方の個数を $U=\lfloor a/2\rfloor+\lfloor d/2\rfloor$ とすると、アーベル平方はちょうど $U+3+(a\bmod2)+a\,\mathbf1_{d\text{ even}}$ 個。普通の平方は単色の $U$ 個ですべて。中央のランを4から5に延ばすだけで相異なるアーベル平方がちょうど $a$ 個減る。前巡の普通平方を数える方法が破れる無限族である。手計算の分類に加え、2,862語で実際の相異なる文字列の集合を独立に照合した。全二進語についての原問は残る。次は左右の長い0ランを別々に動かし、この偶奇による増減がどこまで続くか判別する。[全分類と証明](defect-proof.md)・[検査ログ](one-defect.log)・[原典の6ラン以下の定理](https://zushi-math-workshop.hora-algebra.chatgpt.site/notes/six-runs-abelian-squares.pdf)

## 08　第13反復までの4回持ち上げ

第9反復の周期4,096〜4,108の全親から出発し、途中の証人を選び直してよい条件で、第13反復まで続く射影立方の経路を探索。四つの端点すべての各世代のずれに共通の上限を課した。

| 射影 | 前巡の3回の最小半径 | 4回の最小半径 | 第13反復で得た周期 |
|---|---:|---:|---:|
| (1,−7) | 429 | 469 | 486,444 |
| (7,2) | 1,300 | 1,300 | 520,677 |
| (7,3) | 1,113 | 2,048超、上限未確定 | 未確認 |
| (8,3) | 225 | 231 | 501,268 |

(7,3)では特に、前巡に保存した第12反復の証人（開始1,267,086、周期141,548）を固定すると、半径16,384でも次の子はなかった。全中間親を許す場合に検証した不在範囲は2,048まで。陽性3件は実際の各ブロックの文字を数える別実装で全経路を確認した。有限世代の射影についての計算で、無限二進語の存在は未解決。次は(7,3)の中間親を変えたときの選択肢を分類する。[全親の探索結果](radii.log)・[経路照合](route-check.log)・[特定の親での検査](fixed.log)・[原著 §3](https://arxiv.org/pdf/1507.02581#page=5)

## 再現コマンド

リポジトリ直下で実行する。幅34の再生には128ビット整数対応のC++17、オプションのLean検査にはLean 4.36.0とleancheckerを使った。

```sh
python3 -B research-round-10/words/verify_width.py 2 --kernel
python3 -B research-round-10/words/width_growth.py
cp research-round-7/words/width32.cpp /tmp/zushi-10-width.cpp
patch -s /tmp/zushi-10-width.cpp research-round-9/words/width33.patch
c++ -O3 -std=c++17 /tmp/zushi-10-width.cpp -o /tmp/zushi-10-width
python3 -B research-round-1/05-08/width_graph.py 1 /tmp/zushi-10-graph
/tmp/zushi-10-width /tmp/zushi-10-graph 34 /tmp/zushi-10-certificate
```

```sh
c++ -O3 -std=c++17 research-round-10/words/four_edit.cpp -o /tmp/zushi-10-edit
for k in 0 1 2 3 4 5; do /tmp/zushi-10-edit "$k"; done
cp research-round-7/words/code_obstruction.cpp /tmp/zushi-10-four.cpp
patch -s /tmp/zushi-10-four.cpp research-round-10/words/four.patch
c++ -O3 -std=c++17 /tmp/zushi-10-four.cpp -o /tmp/zushi-10-four
# 全120語の未完試行を初期状態から再開する場合
/tmp/zushi-10-four four 0 35 1
```

```sh
python3 -B research-round-10/words/one_defect.py
c++ -O3 -std=c++17 research-round-7/words/radius.cpp -o /tmp/zushi-10-radius
while read -r d e rest; do /tmp/zushi-10-radius "$d" "$e" 4 2048; done < research-round-10/words/radii.log
python3 -B research-round-7/words/check_routes.py 10
c++ -O3 -std=c++17 research-round-10/words/fixed_child.cpp -o /tmp/zushi-10-child
/tmp/zushi-10-child 7 3 1267086 141548 16384
```
