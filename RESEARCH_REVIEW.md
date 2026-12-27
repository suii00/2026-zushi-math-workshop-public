# 全16問の研究評価

2026年12月26日。公開版 `05f4401` までの初期ノート・第1〜20巡・集中研究を読み直し、第21巡で加えた成果と問題13の続編を併記した。判定と再検証は AI による。人間の専門家による査読、優先権の認定、全プログラムの再実行は行っていない。

**一つだけ読むなら、問題13の[一辺の削除が効く頻度と典型形](research-round-21/solitaire/README.md)。** 問いは「いつか一例もなくなるか」から「例外はどんな形で、どれほど少ないのか」へ変わる。駒を遠くまで送るのに必要な手数と、遠くの駒に残る影響力を反対側から見積もると、同じ黄金比が現れる。その距離が、ほとんど全ての例外に共通する道の長さまで決める。原問への近さでは[被覆数とマッチング数が等しい全連結盤の半分下界](lean/edge-loss/KonigHalf.md)と[差が二までの場合への拡張](lean/edge-loss/AllTwoGaps.md)が上だが、離れた二つの見方が一つの式に結び付く点で前者を選んだ。

[読者向けの選集](RESULTS.md) · [評価基準](QUALITY.md) · [次に調べる問い](RESEARCH_PRIORITIES.md) · [各巡の時系列](NOTES.md)

問題13で引用した直径4の木の下界には[訂正と等号分類](lean/edge-loss/DiameterFour.md)がある。既報の厳密値から出る鋭い評価は $6F\ge5\alpha-5$。十点の既報例で比は $5/7$ になる。

[問題13の既報の再点検](lean/edge-loss/PriorSolitaire.md)で、線グラフの最大終局残数と、到達の整数計画を確認した。[取り出しの順序によらない最小費用](lean/edge-loss/Army.md)は後者の応用である。[木の根への最大補給数](lean/edge-loss/Service.md)は、任意の初期配置から二次時間で求まる。余分な駒を許さない終局を判定するには別の議論が要る。

## 何をどこまで信頼できるか

評は各行で取り上げた成果に付けた。問題の難しさや過去の研究計画の等級とは独立である。各番号から、補題、反例、探索記録、訂正対象を含む分野別評価に進める。「初出未確認」は同じ主張の優先権を確定していないという意味である。

| 問題と評 | 数学者に薦めたい点 | 正しさと原問への距離 | 既報との差・新規性 |
|---|---|---|---|
| [01　S](review/games.md) | 偶数の必敗局面を半分にすると勝てる。最小4頂点、連結なら5頂点。六山全正でも無限族 | 小型の分類、有限再帰と帰納。古い一様六頂点例は Lean。六山の全分類は残る | 三角形の一例は既知式から出る。Horrocks 問29への回答、最小性と全正族は初出未確認 |
| [02　A](review/games.md) | 四山の差を固定すると補完値の周期の密度和が全域被覆を保証する | 36組で最終上限36。法3への還元は全入力長。大きさが全て異なる四山の一般論は残る | 固定二山の周期自体に重複あり。密度による被覆と還元は初出未確認 |
| [03　A](review/games.md) | 等しい二山が最小勝利手を両方向に無限倍率で変える最初の高さが6 | 二山が6以下の28行を全第三山・全初手上限で形式化。一般二山は残る | 既知の補完値表から勝利手の位置まで進む。同じ分類の初出未確認 |
| [04　A](review/games.md) | 一山を27に固定しても勝敗の一問が法15の計算を含む。群表示の破綻も短い | ゲームからの還元を形式化。回路下界は外部定理。有限機械の存在は未決 | 小さい行の先行表あり。還元と群表示の優先権は未確認 |
| [05　A](review/words.md) | 普通の反復と、同じ語を二つ混ぜた反復を一緒に避ける | 四文字、半長が順に2以上・437以上。証明と有理数検算。短い混合は残る | 全半長の原問や五文字版と区別。同条件の既報は未確認 |
| [06　B](review/words.md) | どの46文字の窓にも各文字の局所的な偏りが必要 | 有限列挙を再現。長さ45の境界は鋭い。無限語の可否は残る | 局所制約の初出未確認。元の長い有限語は Keränen に帰属 |
| [07　A](review/words.md) | 文字数をそろえた長さ $p$ のブロック列では、平方の少なさが普通の周期を強制する | 因子の長さ $n$ に対し $(n-p^2-3p+2)/2$ 種類以上。任意の二進語は残る | 周期抽出は既報。二次誤差の必要例は文字種も増やす。二進の最良誤差は未確認 |
| [08　A](review/words.md) | 特定の無限語を短い二進符号に写す手法が失敗する理由を閉路で説明 | 指定範囲の証書を再生。無限語全般への否定を含まない | [Uyar の肯定解の報告](https://aliuyar.dev/math/binary-abelian-cubes/)あり。外部証明は未追試。短い符号の限界は初出未確認 |
| [09　A 暫定](review/numbers.md) | 局所的な素因数条件から大きな集合間の辺を保証し、円を完成させる | 十分大きい全 $n$ の平方自由な概素数版。篩の外部入力・一様性は専門家の確認待ち。素数版は残る | 隣接和と隣接積の違いが本質。三式それぞれの先行例は未確認 |
| [10　A](review/numbers.md) | 商の剰余列がどの長さでも戻れば、素数列そのものが戻る | 回帰との同値は Lean。有限反復の改善は手証明。回帰の必然性が未解決 | 初期最大値の定数倍を否定した Hora の結果と両立。判定条件の初出未確認 |
| [11　B](review/numbers.md) | 禁止された整数が何通りの対で説明できるかを倍増前後で比較する | 正の一様な増分は観測範囲内。大きさの一般上界は条件付き | 被覆の数え方は比較可能。初出と漸近的な増分は未確認 |
| [12　B](review/numbers.md) | 零の間隔と最小未出値を分け、経験的な出現期限を反例で絞る | 有限反例と極限の補題。全整数出現は残る | 法固定版は既報範囲と重複。標本内最良値は全域に外挿できない |
| [13　S・A](review/trees.md) | S は[全ての連結二部グラフ](lean/edge-loss/Half.md)を含む[連結 König–Egerváry グラフの半分下界](lean/edge-loss/KonigHalf.md)・被覆数とマッチング数の差が[一つ](lean/edge-loss/OneGap.md)と[二つ](lean/edge-loss/AllTwoGaps.md)の場合への拡張・[全連結盤と全指定穴で $3F_h\ge\alpha$](lean/edge-loss/PairThird.md)と辺削除の頻度・典型形・[個数と本数の分布](lean/edge-loss/AllPhases.md)・[分散](lean/edge-loss/Flux.md)。A は全木、一頂点の削除で森になる盤、一回細分の上端、[全連結盤の一般下界](lean/edge-loss/General.md)、[固定穴の下界](lean/edge-loss/Complement.md)・[その近傍への限定](lean/edge-loss/NeighbourLoss.md)・[未被覆の点の処理](lean/edge-loss/MatchedLeaves.md)・[一般の係数の下限 $3+1/4482$](lean/edge-loss/Margin.md)、[連結二部で $3F\ge\alpha+1$ と完全マッチングがある場合の半分](lean/edge-loss/Paired.md)・[指定穴での半分の切り捨て](lean/edge-loss/AssignedHole.md)と[奇閉路を覆う点数による拡張](lean/edge-loss/FixedPair.md)・[途中局面でのマッチング不足の利用](lean/edge-loss/Deficiency.md)と[未被覆点を使った平方根の加点](lean/edge-loss/Marked.md)から[三分の一の係数の改善](lean/edge-loss/Parallel.md)、さらに[二部で $9\alpha\le19F+3$](lean/edge-loss/Mixed.md)と[頂点被覆数とマッチング数の差での一般化](lean/edge-loss/BeyondCover.md)（根での二重加点を訂正し再検証）・[片方が最大独立集合のときの半分](lean/edge-loss/Weighted.md)と[穴を指定できる条件](lean/edge-loss/WeightedFixed.md) | [辺削除と先端への到達](lean/edge-loss/README.md)、全木・細分の同値は Lean。一点を除くと森になる場合は手証明。個数の精密化と一般下界の準備は手証明を含む。二部とその拡張の諸下界は手証明と有限表の計算。[途中得点から終局への移行と二手順の適用](lean/edge-loss/AssignedScore.md)は Lean。[割当のない隣接駒への加点](lean/edge-loss/Unassigned.md)は手証明。全連結盤の半分下界は残る | 損失例の存在は既知定理から出る。減衰速度・典型形や拡張は初出未確認 |
| [14　S・A](review/labeling.md) | S は極値の第2項と重複のない伝言。A は平面グラフの切断補題 | 誤差 $3\sqrt n$ は手証明。上界は別証明を Lean で確認。平面・内周5の原問は残る | 10頂点例は Klein にもある。上界は既報の帰結。全頂点数での達成精度は初出未確認 |
| [15　A](review/geometry.md) | 偶数点を載せる平行線は3本で二等分を保証し、4本で破れる | 回転による証明。特定の21点を残す配置の分岐は一部未追試 | [Lim が一般問題の否定解を報告](https://hexagonmath.org/pdf/2612.02568v1#page=2)。小さい行数の鋭さの初出は未確認 |
| [16　A](review/geometry.md) | 切断線を知らずに頂点の四項差と面積で候補を除く | 手証明と非凸14頂点例の厳密計算。正多面体どうしの可否は残る | 既知の貼合せ型から出る場合あり。一般の必要条件の優先権は未確認 |

## なぜこの3件を掘り下げたか

1. **13** では、[原典と引用先の照合](research-round-21/solitaire/literature.md)で、存在だけを掲げる動機が薄れた。一方で、重みを一手ごとに追う第13巡の枝と、密なグラフでの逆再生をつなげると、上界と下界の双方に同じ定数を出せた。[英語原稿](output/pdf/edge-loss.pdf)の定理1・2を一組で推す。連結性、固定した損失幅、非同型数という仮定が重要。補足の一頂点拡張は12月25日に `feedback vertex set`、`unicyclic` とゲーム名でも検索した。書誌を網羅した調査は残る。
2. **01** は短い反例一つで古い問いの片方向が決まる。[英文](research-round-21/simplicial/note.md)・[小型分類](research-round-21/simplicial/small-complexes.md)・[先行研究](research-round-21/simplicial/README.md)で最小性と連結性を分けた。山を空にして成分を切る方法が使えない全正の六山にも同じ逆転がある。
3. **14** は[英文](research-round-21/labeling/gossip.md)で、グラフの極値、情報の完全伝達、加算ゲームに一つの構成を与えた。主要項からの差を $n$ で割っても頂点数に応じた振動が残る。[先行例と別検算](review/labeling.md)には、13頂点の排除に最初の通話の情報を使う方法も含めた。

次点の03は形式化の完成度が高く、04は計算の限界を述べる強い結果だが、いずれも次の行へ進む一般原理の解明を優先したい。07は二進に限った誤差の鋭さ、09は解析的な検証が評価を変え得る。10の回帰判定も有力で、一般の軌道について回帰を保証する部分が最大の障害である。

## 研究巡と資料の対応

各巡の全項目は[再開記録](NOTES.md)と[初期の記録](RESEARCH_HISTORY.md)からたどれる。同じ命題の改良は上の6本の分野別評価でまとめた。

| 記録 | 評価を左右した箇所 |
|---|---|
| [初期](problems/)・[第1巡](research-round-1/)・[第2巡](research-round-2/) | 01の周期32への反証と奇数総数19、02の証書の信頼条件、04の群表示、08の有限語、13の固定穴と15の平行線 |
| [第3巡](research-round-3/)・[第4巡](research-round-4/)・[第5巡](research-round-5/) | 六山の対角線更新、Gale とパスの表・証書、16の図の復元、SetNim 予想2の非零条件 |
| [第6巡](research-round-6/)・[第7巡](research-round-7/)・[第8巡](research-round-8/)・[第9巡](research-round-9/) | 語の幅の閉包、三山の補完、枝の組分け、16の貼合せと有理距離。有限探索から一般化できる境目を重視 |
| 第10巡の[11月29日分](research-round-10-nov29/)と[30日分](research-round-10/) | 異なる実行を区別。04の証書と未証明テンプレート、05の固定点、11の増分 |
| [第11巡](research-round-11/)・[Open Math OS](research-round-11/os-results/README.md)・[問題10](output/open-math-os/problem10/README.md) | 原典の周辺問題、01の一様反例、09の有限体、10の回帰、13の辺削除、14の小例、16の撤回。10を対象外とした巡の外も含めた |
| [第12巡](research-round-12/README.md)・[第13巡](research-round-13/README.md)・[第14巡](research-round-14/README.md) | 45件は検討候補。07の非対称7ラン、13の損失と極限、01の幅と周期。候補01-Cを今回の奇数総数定理で決着 |
| [第15巡](research-round-15/README.md)・[第16巡](research-round-16/) | 二つの第15巡記録を照合。02・04の判定機械と回路、14の整数流、15の座標・入射型による条件付き分類 |
| [第17巡](research-round-17/README.md) | 03・07・09・13の草稿と Lean で実際に証明された命題の対応 |
| [第18巡](research-round-18/README.md)・[第19巡](research-round-19/README.md)・[第20巡](research-round-20/README.md) | 概素数円の族、03の同時勝利、04の別予想の既報、07のブロック、13の細分、14の逆算、15の残存点、16の射影 |
| 集中研究 [02・04](sprint-p04-p02/sprint_report.md)、[13](sprint-p13/sprint_report.md)と[別証明](sprint-p13-newproof/sprint_report.md)、[14](sprint-p14/sprint_report.md)と[最小次数3](sprint-p14-d3/sprint_report.md) | 固定行の周期、木の同時帰納、頂点追加の障害、平面グラフのカットの仮定と延長の順序 |
| [第21巡](research-round-21/) | 3原稿と検算、分野別の検証・訂正、追加定理。[奇数総数](review/games.md)・[二次誤差](review/words.md)・[一頂点拡張](review/apex.md)・[折れ線の例](review/geometry.md)も参照 |

## 検証記録と訂正

**対象の母数。** 基準コミットの追跡対象は2,220ファイル。Markdown 434、Lean 223、単体 PDF 14件40ページ、ZIP 4件。履歴中の同一ファイルの全版を数えたものではない。各分野で証明と対応する根拠を選んで再計算した。別担当が同じソースや補題を共有した箇所もあるので、独立性の強い証拠としては別実装、別証明、原典との一致を優先した。

- **PDF と証書。** 全ページをレンダリングして確認。[第17巡の3編](research-round-17/README.md)は03が13ページ、09と13が各8ページ。第1・4・6・9・10・11・15巡の一枚資料11件は当時の数値と記載範囲で読んだ。4 ZIP の展開検査と Gale の2アーカイブの照合（180・403ファイル）、パスの目録と同梱 PDF の重複、SetNim の Lean ソースの一致を確認。各 ZIP 内の生成証明を全て再ビルドしたわけではない。第21巡の新しい8ページの PDF は TeX から Tectonic で再生成し、全ページを確認した。
- **第17巡。** Lean 4.36.0 で [ビルドと依存公理の記録](lean/round17/README.md)を再現。52件の出力を照合し、LeanChecker で25モジュールを再生した。03は分類自体、13は細分盤の上端の特徴付けまで。07の単峰語と09の概素数円は部分補題。第21巡の[枝の評価](research-round-21/solitaire/Branch.lean)4件は同版で標準公理の範囲。
- **問題13の辺削除で増える向き。** [高々二駒の証明](lean/edge-loss/Reverse.md)では、追加した辺全体を覆う一頂点につき二手で済む。[上界と九点での達成](lean/solitaire-gain/README.md)は Lean で検証した。九点以上の各点数での達成は補集合からの手を追う手証明、八点以下は有限検査。[二駒増える盤の数の下界](lean/edge-loss/ReverseLower.md)も得た。さらに、頭部内の削除で極限費用が下がる場合に[正規化した削除前の費用の上限を有限探索に帰着](lean/edge-loss/ReverseCut.md)した。[根の分岐で一段節約する評価](lean/edge-loss/Four.md)からその値は $\varphi^{-4}$ 以下である。半分下界を[二部に近い盤に移す](lean/edge-loss/TargetRepair.md)ときにも使える。
- **問題13の二部盤での途中局面。** 各成分に穴があれば、[片側の駒数と穴に付けた組の数を合わせて三分の一を保証](lean/edge-loss/BipartiteState.md)。係数は最良、手証明と九点までの検算。初出未確認。
- **問題13の一般下界。** [全連結盤と任意の初期穴で $3F_h\ge\alpha$](lean/edge-loss/PairThird.md)。[満杯成分から開く手順](lean/edge-loss/OneThird.md)と、割当のある駒の対を越える手を使う。指定穴で鋭い。[独立な導出](lean/edge-loss/SingleSharp.md)で手証明と六点までの分類に帰着した。[英語稿](output/pdf/fixed-hole.pdf)でその分類も手で示し、計算機への依存を除いた。穴を選ぶ原問の半分には差がある。初出未確認。
- **問題13の二部の局面への帰着。** [補集合の入口で穴を送り直す](lean/edge-loss/Through.md)と、一穴から進めて占有部分を二部にし、最初の最大独立集合内に空いた穴を一つを除いて全て外の駒と組にできる。経路の合法性と準備後の評価は Lean。初出未確認。
- **問題13の占有成分数。** [任意の穴のある局面](lean/edge-loss/Components.md)で占有成分数の半分を残せる。穴を送る準備と合わせ、互いの距離が三以上の集合の半分を指定穴でも保証した。二つの境界で同じ四点の道が等号例となる。手証明と小盤での検算、初出未確認。
- **問題13の指定穴とクリーク。** [目標に隣点が一つずつの場合](lean/edge-loss/Private.md)は、どこを穴にしても半分を切り上げまで保証できる。マッチング数によらず、クリーク間の辺を使う手証明である。[マッチング辺への対の追加](lean/edge-loss/Absorb.md)では、自由穴で使う途中得点を保ったままクリークを大きくできる。
- **問題13の半分下界を奇閉路のある場合へ。** [最大独立集合の共通部分を最小にする証明](lean/edge-loss/KonigHalf.md)は、最小頂点被覆数と最大マッチング数が等しければ半分を保証する。同時交換のための目標を手順の前に選び、交換する点は途中得点が分かってから決めるところに価値がある。二隣点の場合と合わせて二つの有限計算に依存する。一般の連結盤をこの範囲の成分と互いに重ならない辺に分ける[マッチングの補題](lean/edge-loss/CoverMatch.md)は Lean で検証した。[別実装](lean/edge-loss/AuditKonig.md)でも等式条件での最終表を検査した。[差が一つでも半分を残せる](lean/edge-loss/OneGap.md)。両端を取り除くと等式を回復する一辺から、二本の辺を残して根付ける。[差が一つの最終表の監査](lean/edge-loss/AuditOneGap.md)も通った。[差が二で被覆側の二対が隣接する場合](lean/edge-loss/AdjacentGaps.md)は、根を移して結合し直すことで半分を保証できる。[二対を橋の道で結び、道の内点の次数が二の場合](lean/edge-loss/BridgeGaps.md)には、二手順で目標を取り直して長さに応じた改善を得た。[共通隣点が四点削除後の最小被覆に入れる場合](lean/edge-loss/CommonCover.md)には、分岐しても最小被覆に入れる選び方を保って交換できる。[その点が全ての最大独立集合に入る場合](lean/edge-loss/CommonTarget.md)も、中央の点と両端の相手を確保し、結合する辺を選び直すと半分を保てる。[距離三での結合](lean/edge-loss/ThreeGaps.md)は中央がマッチング辺かで分け、一度外した枝を必要なときに戻す。[道の内点間にマッチング辺がなければ](lean/edge-loss/Alternate.md)、交互に未被覆点が並ぶときも両端の四角形を保って解ける。さらに[差が二の全例](lean/edge-loss/AllTwoGaps.md)で半分が残る。反例ならどの内部辺で切っても結合できないことを反対側の表で試し、道の長さに関する帰納を四段階で強める。差三では、独立数を保ち、取り除くと被覆数とマッチング数の差が零になる三対について、[六端点が連結](lean/edge-loss/ConnectedPairs.md)か[三対に共通の隣点がある](lean/edge-loss/ThreePairHub.md)場合を解いた。[七点の道](lean/edge-loss/SevenPath.md)を使う場合には、さらに三点への指定に条件がある。差がさらに大きくても[差が $t>0$ なら $2F\ge\alpha-5t+3$](lean/edge-loss/MatchingGap.md)。こちらは表に一種類を追加する別の計算である。初出と人による査読は未確認。
- **問題13の半分下界。** [交互道で保護する点を選ぶ証明](lean/edge-loss/Half.md)で、両方の部に最大マッチングの未被覆点がある場合を含めて全連結二部グラフで証明した。長い道で一方の得点が低くても、相補的な二通りの合計で処理できる。[同じ目標だけを使う証明](lean/edge-loss/TwoNeighbours.md)は二部性を外し、最小頂点被覆が一意でその大きさがマッチング数に等しい場合も扱える。[完全マッチングの場合の強化](lean/edge-loss/PerfectRoot.md)では、初期穴にできる点の条件も得た。[全連結二部で初期穴を任意に指定する](lean/edge-loss/AssignedHole.md)と、切り捨てた半分までは必ず残せ、五点で鋭い。全ての大きさの木を有限表で扱う計算機援用証明であり、全連結盤での成否、人による査読、優先権の確認は残る。
- **問題13の辺削除。** [別の Lean プロジェクト](lean/edge-loss/README.md)で第21巡の定理1・2を独立に証明。連結な盤から出発し、削除後も連結な場合を扱う。固定した正整数 k ごとの対数の主項、最大損失の線形性、典型形から外れる割合の指数上界を含む。Lean 4.37.0-rc1 と固定版の Mathlib で[248 件の依存公理](lean/edge-loss/axioms.log)を照合し、集約ファイルを含む 137 モジュール全てを LeanChecker で再生した。木の証明書 51,637 件も独立な列挙と照合した。検証した範囲には[手数をコピーごとに分ける操作](lean/edge-loss/EdgeLoss/Margin.lean)と[選択後の平均の評価](lean/edge-loss/EdgeLoss/SelectEntropy.lean)を含む。個々の有限表の帰納仮定と、盤の計数に確率の補題を適用する部分には手証明が残る。[続編](lean/edge-loss/Next.md)は、損失のある盤の中で $k$ 駒以上失える割合を、35 から最大損失まで一様に $2^{-\Theta(kn)}$ と評価する。[二駒まで広げる証明](lean/edge-loss/Save4.md)は手証明と有限検査を含む。人による査読、新規性の確認、非連結の場合の形式化は残る。
- **問題13の頻度の次の項。** [二つのハブを持つ一族での非同型数](lean/edge-loss/Profile.md)は、道の偶奇と接続先を合わせた後も正規化した剰余が収束しない。手証明の要点は、接続先を最大独立集合にあえて当てる場合と避ける場合を使い分け、上界では接続点の外部近傍も数えたことにある。その後、[一駒以上失う盤全体の非収束](lean/edge-loss/Oscillation.md)を示した。手証明と二系統の有限証明を組み合わせた成果である。[木の目標を一駒減らす](lean/edge-loss/Omit.md)と、二駒以上の損失の条件付き割合は $2^{-2n+o(n)}$ 以下となる。これで指数の規模が $\Theta(kn)$ となる最初の $k$ は 2 と決まった。[一駒以上を失う盤を相対誤差で数える式](lean/edge-loss/Relative.md)では、短い二本の腕の対称性まで個数に反映される。[二駒の指数](lean/edge-loss/Save6.md)では同じ位相の振動が一駒より 6 だけ下がって現れることまで決まった。木と最大独立集合の組で深さの総和を最小化すると、補給を安くする目標の交換を妨げる辺を局所的に扱える。有限基底は C++ で検証した。[二駒の形の定理](lean/edge-loss/Rigidity2.md)では、定数割合の節約を拒む末端を六組に絞ってから、余分な辺を加えた配置を調べた。残る二種類はそれぞれ同じ指数に達する。[形別の相対式](lean/edge-loss/Relative2.md)では、十二点の木と一駒不足の盤で、取り付ける道の長さを一点ずらすと同じ整数条件が現れる。[二駒以上を失う辺の本数](lean/edge-loss/Unique2.md)では二本目の確率に指数的な上界を得た。[近道を固定長の道にする構成](lean/edge-loss/Several2.md)では、途中の一点をどちら側に残しても二駒を失い、確率が $2^{-n}$ の多項式倍以上となる。[二駒不足の形の例外数](lean/edge-loss/RareShape.md)では、次数の閾値を一度下げることで、例外のほとんど全てを「密な遠端に低点を一つ足したもの」と特定した。[二本目の確率の指数](lean/edge-loss/DoubleExponent.md)は 1 と決まった。典型的な二形を外れたときの節約を一段まで伸ばし、遠端の最小次数を下げたままで二つの重みを使い分ける。[二本目の対数確率の誤差](lean/edge-loss/SmallCut.md)は対数の二乗以下になる。木から外れる低点を高々一つに絞ると、切断条件を満たす最小の大きさに応じて次数の閾値を下げられる。[二形以外の有界な頭部に一本の道が付く場合](lean/edge-loss/PathPrice.md)は、一点小さい盤での二駒不足の個数の定数倍で抑えられる。持ち上げが三段とも等号になれば逆向きの要求は先頭だけになる。この部分は Lean で証明した。[浅い層の分岐](lean/edge-loss/ShallowPrice.md)で余分な点を一つに絞り、道の途中の一点は動かさずに残すか一度だけ使うことで同じ境界を適用できた。[実手順の射影](lean/edge-loss/PairProjection.md)では、長い道があるときの遠端内部での追加を排除した。逆向きの手だけを割り引く費用を導入し、余分な往復の削除が何段先でもこの費用を増やさないことを Lean で証明した。[固定頭部での極限費用](lean/edge-loss/FinitePrice.md)は初期穴と目標を最適化しても有限計算で決まる。[複数の最短路を経由する補給](lean/edge-loss/Routes.md)では、使った道を満杯に戻してから次の道に移り、低点の枝分かれを許す場合にも高点内部の追加一辺で二駒増やせないことを示した。[固定した損失幅全てに共通する個数比](lean/edge-loss/AllK.md)では、端部の分類を経ずに、独立数に届かない盤に区別できる近道を付けた。自己同型で動く点を定数個に抑えるだけで、同型を除く場合も同じ主項になる。[切断後の最大数](lean/edge-loss/Inserted2.md)は、任意の固定本数と損失幅で指定通りになる。切れた近道を整える前に、頭部が道から一度だけ駒を使うことで遠端をほぼ満杯に保てる。[典型的な二駒不足の盤に一点を加えるとき](lean/edge-loss/InsertedUpper.md)は、その接続先を自由にしても同じ主項となる。[二本以上の盤全体](lean/edge-loss/PairCases.md)は一点小さい盤で一本以上ある個数のほぼ半分となる。最後に二点から遠端へ接続する場合を二つの重みで処理して、道の偶数位置への挿入だけを主項として残した。[固定次数のモーメントと分散](lean/edge-loss/PairMoments.md)では、低点どうしを結ぶ例外的な辺を持つ盤だけを別に数えて、大きな多重度の影響を抑えた。[隣り合う頂点数での比](lean/edge-loss/Consecutive2.md)は、遠端の一点を減らして接続先を一つ増やす対応で通常の位相の極限が決まる。これにより二本目の確率を $n 2^{L-n}$ の定数倍で抑える方針を棄却できた。[近道を付けられる最後の一点](lean/edge-loss/Shortcuts2.md)は両形で共通の次数条件を持ち、二駒以上失える盤を相対誤差 $O(n^{-1/2})$ で数えられる。[形が交替する整数](lean/edge-loss/Switch2.md)はフィボナッチ数ごとに一つで、そこでも両方の比率が固定した正数を超える添字の密度は 0 である。[三駒の上界](lean/edge-loss/Save8.md)では二駒までの省略を子に配分し、側枝の総点数と全体での最大性も使って一駒から八段の節約を得た。[交換の再検査](lean/edge-loss/Save8Audit.md)で 510 件の交換と側枝の処理を別に確認した。さらに[葉を外す帰納](lean/edge-loss/Save9.md)で九段を節約した。縮めた木で元の目標が極大とは限らず、交換でしか解決できない木は再検査に回す。[短い要求を上に渡す方法](lean/edge-loss/Save10.md)では最初の二文字の条件を末端ですぐ課さず、親か祖父の段で満たして十段まで進めた。[兄弟の枝から駒を渡す方法](lean/edge-loss/Save11.md)は、分岐点を飛び越す一手で補給と返却を同時に済ませる。[分岐する十七点の木](lean/edge-loss/Seventeen.md)がこの上界に届き、一駒からの指数差は 11、二駒からの差は 5 と定まった。[二群の重みを終局に応じて変える](lean/edge-loss/TwoCentres.md)と各 $k\ge3$ で $6k-1$ 点の頭部を得る。144状態の得点評価は Lean でも示した。指数差が $6(k-1)$ となる予想は各 $k\ge3$ で棄却した。[群の数を増やす](lean/edge-loss/FansFull.md)と手証明で $\lceil16k/3\rceil+1$ 点にできる。[四角形を並べた場合](lean/edge-loss/SquareFan.md)は、受け取る手と渡す手を別に数えることで補給費用を決定した。$k\ge19$ で先の構成を上回り、指数差の上極限を $5k+1$ 以下にできる。[四角形が十分多ければ](lean/edge-loss/SquareSupply.md)、任意の枝を加えたときも極限費用は各枝の計算から分かる。[木の一成分](lean/edge-loss/TreeCost.md)は、根の補充を無料にした手数の超過分だけではこの五点当たり一駒に届かない。[十九点の道かそこに葉を一枚付けた末端](lean/edge-loss/Tail12.md)なら、交換を妨げる辺を仮定するたびに別の交換を試し、十二段の条件付き上界を得た。[十九点以上で葉が二枚までの末端](lean/edge-loss/Fork12.md)にも、二本の腕をまたぐ辺を使って広げた。[十九点の道に付ける葉の数と位置の制限](lean/edge-loss/Caterpillar12.md)も外した。[根からの最長の道の外に二十点以上あれば](lean/edge-loss/Height20.md)、十二段を手証明のみで得る。[七点の枝の反例族](lean/edge-loss/ArmBarrier.md)により一般の $k$ に対し定数本の枝だけで目標を交換する方針は棄却できた。局所得点表と木全体の不等式から必要本数を取り出す部分は Lean でも確認した。
- **問題13の典型形を二つとも除いた場合。** [二本腕から外れた盤の三本腕への集中](lean/edge-loss/SecondShape.md)を示し、さらに[どちらでもない盤の相対個数](lean/edge-loss/ThirdRelative.md)で、入口の一つ前に低点が接する項を見いだした。低点が誘導する木だけを見れば二本腕と同じでも、高点への接続位置が個数を変える。通常の閾値 $n^{3/4}$ で二種類の比が任意の正の定数へ近付く列を構成した。構造定理と確率補題に依存する手証明で、小盤の独立集合と補給手順は別に検算した。小さい閾値での相対誤差は未解決。
- **問題13の二駒損失辺の本数の分散。** [連続比の最大規模](lean/edge-loss/Spikes.md)から、二本目の確率と分散が最大になるときの係数まで決まる。フィボナッチ数の近くで接続先を一つ増やせる場合の寄与を整数分布で捉えた。[一駒以上に対する二駒以上の割合の単調性](lean/edge-loss/Drop.md)は交替点の比較で得られ、指数だけの定理より細かい。既存の手証明と有限表に依存する。初出は未確認。
- **問題13の任意の固定した損失幅。** [費用の最大値から指数と集積区間を求める定理](lean/edge-loss/AllExponent.md)により、二つの幅の間で振動が相殺するかは、正規化した最大費用の比が黄金比の整数べきかで決まる。両端部の大きさと合法手順の探索を有限に抑えたことを高く評価する。一般部は手証明で、全探索を現実的な規模に抑える保証はない。実際の相殺は三駒まで確認した。一駒で[端部を指定した場合](lean/edge-loss/Lag.md)には相殺しない例があり、位相差は無理数になる。漸近式を仮定した後の[集積区間と収束条件](lean/edge-loss/EdgeLoss/Profile.lean)は Lean で証明した。[相対近似](lean/edge-loss/AllRelative.md)では、端部の自己同型群を残して標識の有無の両方を扱える。[隣り合う頂点数での個数比](lean/edge-loss/Consecutive.md)も任意の固定幅で求め、振動が相殺するときに限り、二つの幅でほとんど全ての頂点数での伸び率が定数倍になることを示した。
- **問題13の大きい損失幅での指数。** [指定穴での残数と頂点境界を使う比較](lean/edge-loss/CutSpacing.md)で、$\frac52 k-O(\log k)\le-\log_\varphi\Theta_k\le5k+4$。先に頂点数、次に損失幅を大きくすると[一駒当たりの指数は単一の値に収束する](lean/edge-loss/Slope.md)。さらに[損失幅が無限に増え、頂点数に対する比が 0 に近付く場合](lean/edge-loss/Joint.md)にも同じ値に収束する。極限の係数は[通常の対の数に比例する余裕](lean/edge-loss/Margin.md)から $3+1/4482\le\gamma\le5$。下限の改善は小さいが、点数を増やしても消えない。木の帰納に使う有限表は[省略した入力の照合](lean/edge-loss/audit_margin.py)も行った。表の生成規則は共通である。根付きグラフの手数による変分式があり、[密な部分での補給と指定集合への到達](lean/edge-loss/DenseTarget.md)、層の見積もりと上下の評価からの収束を Lean で検証した。
- **指数の上界を与える構成。** [頭部から根を除いた各成分が十二点以下なら](lean/edge-loss/SmallFans.md)十分大きい $k$ で四角形の束の構成が唯一の最適解となる。この制限を外すと、[二分木に沿う二本の枝で $k\ge6$ の全てで四角形の束を上回る](lean/edge-loss/BinaryFans.md)。同じ構成から指数の上界は偶数で $5k-1$、奇数で $5k+2-\log_\varphi 2$ まで下がる。[木を混ぜた二本の枝](lean/edge-loss/MixedFans.md)では奇数を $5k$ に改善し、閉路数を制限しても一次式に対する上側のずれを定数にできる。[根の一つ分を節約して閉路を切る](lean/edge-loss/CactusPrice.md)と、サボテンでは下側のずれも 11 以内となる。[五十点の枝](lean/edge-loss/EvenFans.md)で奇数 $k\ge11$ でも $5k-1$ まで改善した。
- **一成分の手数超過。** [単閉路の一成分では全域で $5d\le |A|$](lean/edge-loss/UnicyclicAll.md)かつ[五点の四角形を除き $5d\le |A|-1$、二閉路の十五点で新たな等号例](lean/edge-loss/UnicyclicSharp.md)を得た（[閉路長五までの別閉包](lean/edge-loss/UnicyclicCost.md)も参照）。[独立な代表でクリークを覆い、代表を消しても連結な場合](lean/edge-loss/CliqueLinks.md)には、独立な単独点を許しても上界が成り立ち、[等号は五点だけ](lean/edge-loss/CliqueRigidity.md)である。単独点の代わりに[代表を固定しないクリークも許す](lean/edge-loss/ClusterStars.md)ときも上界が成り立つ。[二閉路サボテン](lean/edge-loss/CactusTwo.md)と [θ 型](lean/edge-loss/Theta.md)の両方で全ての根の上界を得た。[閉路階数三の全体](lean/edge-loss/Tricyclic.md)も、二連結ブロックと根の位置で分類して同じ上界を得た。
- **閉路階数四の細分。** 階数四の[二連結盤での 16〜99 点への帰着](lean/edge-loss/RankFourSize.md)は、[根を保った道の追加](lean/edge-loss/EarThree.md)による増分と、短い道だけに残る閉路の重なりを組み合わせた。さらに[一度だけ使った辺の同時延長](lean/edge-loss/Stretch.md)を使い、[全十七核の任意の細分で $5d\le n-1$ かつ $d\le10$](lean/edge-loss/RankFourStretch.md) を得た。6,251,579 手順の再生と範囲の検証は探索と別に実装した。核の代表と手順を延ばす補題は共有する。付属木のある一般の階数四には適用していない。
- **橋と付属木。** その後[葉がない全ての階数四の盤](lean/edge-loss/RankFourLeafless.md)へ拡張した。追加 94 核でループと平行辺を区別し、根の全 685 代表を別の列挙で照合した。初手を含む二回の U で十分であり、[一回で足りない例](lean/edge-loss/TwoU.md)もある。[深さ優先探索の木を使う](lean/edge-loss/LeafBound.md)と、根以外の葉の数 $\ell$ と閉路階数 $\beta$ から二点以上の任意の連結盤で $d\le3(\ell-1)+5\beta$ を得る。また[根を付けた道に移すための四列の入替え](lean/edge-loss/RankFourLeaves.md)で、階数四の任意の盤に $d\le10+3L$（$L$ は根も含む葉の数）を得た。葉一枚で残る 64 点までの検査は未了。[長さの分割](lean/edge-loss/StretchCover.md)については有限の証明木から全域の結論が従うことを Lean で確認した。列挙結果とその証明木との対応は未形式化。
- **サボテンへの帰着。** [根とその隣の一点を除けばサボテンの森になる場合](lean/edge-loss/AdjacentDeletion.md)も、二群への分割と一接点の切断で覆える。 [独立数を保って一点を除くとサボテンの森になる場合](lean/edge-loss/CactusOptional.md)は、六閉路の一型を保留することで全ての根を扱えた。削除で独立数が下がる場合も、[非連結になる場合](lean/edge-loss/CactusDetached.md)と[木になる場合](lean/edge-loss/CactusWood.md)まで進んだ。後者では接点が葉なら親と一緒に切る。
- **サボテンでの上界と等号。** [サボテン全体](lean/edge-loss/CactusAll.md)にも拡張でき、等号なら根は必須の葉である。[四本の腕の構成](lean/edge-loss/EvenSquares.md)では五十点以上の十の倍数でも等号となる。[サボテンで等号になり得る点数](lean/edge-loss/CactusOrder.md)はこれと十で割ると五余る位数に限る。[閉路階数 $\beta$ による上界](lean/edge-loss/CactusRank.md) $31d\le6n+2\beta-1$ はサボテンで鋭く、頭部の閉路上限と損失幅の比が $1/2$ で係数が 5 に達する。[五十点の等号例は一意](lean/edge-loss/CactusUnique.md)で、[偶数点での強化](lean/edge-loss/CactusParity.md)により点数と閉路数の上限を指定した最大超過が決まる。グラフの構成と上界を仮定し、[式の上下の一致](lean/edge-loss/EdgeLoss/CactusRank.lean)を Lean で検証した。
- **木での最適値。** [木での手数超過の最大値](lean/edge-loss/TreeOptimal.md)は $\lfloor(6n-1)/31\rfloor$ で、頭部を木に限ったときの極限は $31/6$。[終点を二色の一方に固定](lean/edge-loss/ColorCost.md)すると、完全マッチングのある木でも両色とも指数的な手数を要する場合がある。[森にするための最少削除点数と損失幅の比を指定した極限](lean/edge-loss/FeedbackSlope.md)は、二種類までの成分による凸結合の下限である。有限検査と組合せ論による証明。一般の頭部の最良の定数と初出は未決。
- **問題13の不足と点の削除。** [一点か二点を除く手証明](lean/edge-loss/Spacing.md)で、残る盤を連結に保ち、不足の減少を高々一駒にできる。固定したどの $k\ge1$ でも $k$ 駒以上の損失を持つ盤でさらに一駒失える割合は $2^{-n+O_k((\log n)^2)}$ 以下。指数の個別の値を知らなくても比較できる。
- **問題13の二本の確率を訂正。** [内部の弦](lean/edge-loss/Chord.md)の旧版で外への二本を除いた議論には[反例](lean/edge-loss/EvenPair.md)がある。道の長さが偶数なら、遠端の最大独立集合のうち入口の隣点を避けるもの全てに共通する点が、二本目の候補になる。[入替えの数え上げ](lean/edge-loss/ForcedPair.md)で二本の確率と分散を再評価した。全変動距離での既存の近似は有効である。[英語稿二本と検証範囲](research-round-25/solitaire/README.md)に頻度の振動と損失辺の条件付き分布をまとめた。[偶数長](lean/edge-loss/SecondWave.md)と[奇数長](lean/edge-loss/OddWave.md)では黄金比の位相をそろえても独立数の丸めによる変動が残る。[既報との照合](lean/edge-loss/PriorWave.md)を行い、独立数の集中と確率不等式そのものについて新規性は主張しない。
- **問題13の遠端内部に辺を加える場合。** [一つの無作為グラフを含む全ての遠端での判定](lean/edge-loss/CoreGain.md)は、手に使える辺と最後に独立性を求める辺を分離した。固定した二点以上に接続する場合の結果で、接続先自体を動かす場合は含まない。
- **問題13の補給。** [十二頂点の例と一般定理](lean/edge-loss/Delivery.md)は任意の配置から先端へ届ける別の問い。[有限検査](lean/edge-loss/check_delivery.py)は小さな補給グラフの全5,115盤・981,708配置などを照合した。標識付きの補給グラフでの到達半径の振動から、同型を除いた辺削除の頻度の振動は導いていない。
- **その他の Lean。** 01、[10](output/open-math-os/problem10/README.md)、[13の全木](lean/problem13-all-trees/AllTrees.lean)、[14のカット](lean/problem14-cut-reductions/)、[第15巡の5本](research-round-15/lean/)を再検査。14の[極値上界](research-round-16/graphs/verify_dyadic14.py)は Lean 4.37.0-rc1 と Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` で12件、15・16は[異なる37宣言](review/geometry.md)で標準公理の範囲を確認した。
- **要注意の宣言。** コメントを除く簡易走査で `sorry`・`admit` の使用は見つからなかった。全定理の依存閉包を調べた結論ではない。[02の初期証書](research-round-1/02-audit/open-math-os/GaleFive.lean#L62)の `native_decide` はネイティブ計算の正しさに追加の信頼が要る。[第2巡](research-round-2/nim-van-eck/os-verification/README.md)は分割検査に移行。[04の141,035状態](research-round-10-nov29/pass/ThreeArms1024.lean#L40)は `axiom` で宣言した目標であり証明には数えない。後の2,216,447状態の証明と144,252,265状態の計算を区別した。最大表全体は今回再生成していない。
- **Open Math OS。** [第11巡](research-round-11/os-results/README.md)の問い表、判定台帳、証明、撤回を照合。数論の11元体の検算と、グラフの85閉路・86本の道を再生した。元の実行フォルダが要る9本は対象外。ゲーム・語の未同梱 ZIP やクラウドの全実行履歴は検証できない。問題10は公開収録されたソースからビルドし、同梱ログと照合した。

**D とした主な旧記述。** [05・07・08](review/words.md)の確率 $1/4$ を $1/2$ に、引用した定理の範囲と符号の記述を訂正。[11・12](review/numbers.md)では集合の合計を169から170へ、法1の出力の最小前周期を0へ訂正した。13では[二穴の証明](sprint-p13/proof_edge_sum_trees.md)に空点を跳び越す手があり、合法な二通りの手順で補った。[頂点を足す議論](sprint-p13-newproof/sprint_report.md)は反例で取り下げた。[14](review/labeling.md)では外側の順序を固定する場合と並べ替える場合を分離。16の[二重被覆三角形の旧証明](research-round-11/os-results/side-questions-graphs-geometry/checks/dct-retraction.md)は撤回を維持した。第21巡の英文も初稿から[二か所の見積もりを訂正](research-round-21/solitaire/README.md)した。

次の抜粋はリポジトリ直下で実行できる。詳細は[品質基準](QUALITY.md)、[自動検証](.github/workflows/verify.yml)と各分野の再現手順を参照。

~~~sh
python3.12 -B scripts/check_review.py
python3.12 -B research-round-3/gale/rebuild_archive.py --audit-only
python3.12 -B research-round-4/gale/rebuild_os_round4.py --audit-only
python3.12 -B scripts/check_publication.py
(cd output/open-math-os/problem10 && sh verify.sh)
(cd lean/round17 && lake build && lake env lean -s65536 Audit.lean | diff -u audit.log -)
(cd lean/round17 && lake env lean ../../research-round-21/solitaire/Branch.lean | diff -u ../../research-round-21/solitaire/axioms.log -)
(cd lean/edge-loss && lake exe cache get && lake --fail-level=warning build && lake env lean -DwarningAsError=true EdgeLoss.lean | diff -u axioms.log -)
~~~

## 発表先の適性

2026年12月25日に各運営者の案内を確認した。以下は投稿を検討する場合の判断であり、投稿、アカウント登録、権利条件の変更は行っていない。公開前に条件の改訂を再確認する。

| 発表先と一次情報 | 向いているもの | 条件と保留理由 |
|---|---|---|
| [GitHub 利用規約 D](https://docs.github.com/en/site-policy/github-terms/github-terms-of-service)・[利用方針](https://docs.github.com/en/site-policy/acceptable-use-policies/github-acceptable-use-policies) | **研究ノートと再現資料の第一候補**。3原稿、反例、失敗例、検証コード、訂正履歴をまとめられる | 公開物の権利と内容は提供者が確認する。公開時は閲覧とフォークを伴う。このリポジトリの独自部分の [Apache 2.0](LICENSE) と第三者資料の条件を区別する |
| [Hexagon の投稿・撤回条件](https://hexagonmath.org/about) | **13が最有力**。原典との違いと証明を人が説明でき、正しさと関心について合理的な確信を持てた段階で検討 | ORCID、誠実な引用、pdfLaTeX ソースが必要。AI は貢献者欄に入れない。コードは同梱不可で形式証明先も指定あり。12月27日に13の[増加幅を扱う短報](lean/solitaire-gain/hexagon/README.md)を pdfLaTeX で組版確認。01・14は TeX 化が必要。保存等の許諾は撤回不能で、取り下げ後も記録が残る |
| [anonymath.ai の概要](https://anonymath.ai/about)・[規約 §§2, 4](https://anonymath.ai/terms) | AI 主体の数学という趣旨には合う。**権利と匿名性を確認するまで保留** | 対象の学術メールか招待、主に AI 生成であること、CC0 で提供する権限が必要。現行のライセンスだけで全素材を CC0 にできるとは判断しない。仮名でも PDF 属性・名称や公開原稿との照合で結び付く可能性がある。自動審査に誤りは残り得る |
| [arXiv の審査と生成 AI 規定](https://info.arxiv.org/help/moderation/index.html)・[推薦制度](https://info.arxiv.org/help/endorsement.html) | 13・14には分野の読者がいる。**現時点では保留** | 自己完結性、独創性、学術的重要性を説明し、実質的な AI 利用を開示する。AI を著者にせず、人間の著者が全内容に責任を負う。初回・新カテゴリーの推薦要件も確認する |

いずれの場所でも、掲載を専門家による査読と同一視しない。外部投稿前には、読者の立場で再構成した証明、実際に確認した人と範囲、必要な権利と本人の明示的な投稿意思を確かめる。
