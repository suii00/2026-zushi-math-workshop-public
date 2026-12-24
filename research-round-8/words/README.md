# 第8巡　第二の幅32証書と、端を自由にした7ランの定理

| 問題 | 判定 | 次の一手 |
|---|---|---|
| 05 | 置換長37の第2固定点でも幅32を排除。分岐7頂点で1,768,580キューを保存、独立に1,391始動辺、219,750,488状態・309,572,550遷移を検査して空への復帰0。二つの固定点が揃った。 | 幅33では先読みも65文字に増えるので、キューだけでなく将来ラベルの表現を広げる。[証書](32b.txt.gz)・[検査ログ](32b-check.log) |
| 06 | 12対が各々独立に2文字か3文字のいずれかの像を選ぶ36¹²＝4,738,381,338,321,616,896割当をすべて排除。初違反まで最長66文字。[ログ](codes.log) | 長さ1も混ぜる。 |
| 07 | 7ランの長さ (s,b,a,b,a,b,t) の4変数すべてが任意の正整数でも、相異なるアーベル平方は ⌊n/4⌋+1 個以上。 | 内部で2周期ずつ延長する構成を調べる。 |
| 08 | 前巡の4方向で9→10→11の2回に共通な最小半径は順に308,314,319,179。各親・子を選び直して全経路を調べた。[親子孫の全証人](radii.log)・[別検算](route-check.log) | 第12反復まで同じ条件を課す。 |

## 07　四つのパラメータで端を制限しない定理

対象の文字列を 0ˢ1ᵇ0ᵃ1ᵇ0ᵃ1ᵇ0ᵗ とする。中央から a+b の周期を持つ部分を取る。両端の利用可能な長さは S=min(s,a), T=min(t,a)。周期 P=a+b の2倍の長さの窓を動かすと少なくとも min(P,b+S+T+1) 種の普通の平方が現れる。異なる位相が異なる文字列を与えるのは、1周期中に 0→1 の境が一つだけあるためである。さらに最大の零ランから ⌊max(a,s,t)/2⌋ 個、一ランから ⌊b/2⌋ 個の単色平方を加えられる。この和は ⌊n/4⌋+1 以上である。公開短報は全6ラン以下の語を扱い、こちらは指定した無限部分族の7ランを扱う。[短報定理1](https://zushi-math-workshop.hora-algebra.chatgpt.site/notes/six-runs-abelian-squares.pdf)

Leanの証明は (i) 長さの実際の語を組み立て、(ii) 全候補が二つの等しい非空半語を持つ連続因子であることを示し、(iii) 先頭文字、第1ラン長、単色平方の長さで衝突を排除し、(iv) 第4巡の `squareFactors` に対する個数を得る。最終定理は `SevenRuns.Free.arbitrary_ends`。依存は `propext, Classical.choice, Quot.sound`。独立の文字列比較も625語で一致した。[文字列に対する形式定理](MixedSquares.lean)・[算術終段](FreeEnds.lean)・[最終定理のログ](literal-lean.log)・[直接比較](rotation.log)

## 再現

05は `python3 -B research-round-7/words/replay_width.py 32b`。第7巡の対符号化の実行ファイルに `mixed 0 84 0`、持上げ実行ファイルに各方向の d,e と `2 384` を渡す。[第7巡の再現手順](../../research-round-7/words/README.md)

05の再生に `--kernel` を付けると全始動辺と長さ4以下のキューに入る全遷移をLean 4.35.0のカーネルでも検査する。第2固定点の具体的検査命題も公理への依存なし。[幅32・第2固定点のカーネルログ](32b-kernel.log)

Lean 4.35.0を用い、リポジトリ直下で次を実行する。Mathlibは不要である。

```sh
work=$(mktemp -d)
export LEAN_PATH="$work"
for name in Midpoint RunFactors LiteralSquares CountFactors; do
  lean -o "$work/$name.olean" "research-round-4/words/$name.lean" || exit 1
done
lean -o "$work/FreeEnds.olean" research-round-8/words/FreeEnds.lean
lean -o "$work/MixedSquares.olean" research-round-8/words/MixedSquares.lean
python3 -B research-round-7/words/rotation_test.py 8
python3 -B research-round-7/words/check_routes.py 8
```
