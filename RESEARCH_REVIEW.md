# 全16問の研究評価

2026年12月25日。公開版 `05f4401` までの初期ノート・第1〜20巡・集中研究を読み直し、第21巡で加えた成果と問題13の続編を併記した。判定と再検証は AI による。人間の専門家による査読、優先権の認定、全プログラムの再実行は行っていない。

**一つだけ読むなら、問題13の[一辺の削除が効く頻度と典型形](research-round-21/solitaire/README.md)。** 問いは「いつか一例もなくなるか」から「例外はどんな形で、どれほど少ないのか」へ変わる。駒を遠くまで送るのに必要な手数と、遠くの駒に残る影響力を反対側から見積もると、同じ黄金比が現れる。その距離が、ほとんど全ての例外に共通する道の長さまで決める。原問への近さでは[木から一頂点拡張への下界](review/apex.md)が上だが、離れた二つの見方が一つの式に結び付く点で前者を選んだ。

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
| [13　S・A](review/trees.md) | S は辺削除の頻度・典型形・[個数と本数の分布](lean/edge-loss/AllPhases.md)・[分散](lean/edge-loss/Flux.md)。A は全木、一頂点の削除で森になる盤、一回細分の上端、[全連結盤の一般下界](lean/edge-loss/General.md)、[固定穴の下界](lean/edge-loss/Complement.md)、[連結二部で $3F\ge\alpha+1$ と完全マッチングがある場合の半分](lean/edge-loss/Paired.md)・[指定穴と奇閉路を覆う点数による拡張](lean/edge-loss/FixedPair.md)・[途中局面でのマッチング不足の利用](lean/edge-loss/Deficiency.md) | [辺削除と先端への到達](lean/edge-loss/README.md)、全木・細分の同値は Lean。一点を除くと森になる場合は手証明。個数の精密化と一般下界の準備は手証明を含む。二部での三分の一下界は手証明と有限表の計算。全連結盤の半分下界は残る | 損失例の存在は既知定理から出る。減衰速度・典型形や拡張は初出未確認 |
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
- **問題13の辺削除。** [別の Lean プロジェクト](lean/edge-loss/README.md)で第21巡の定理1・2を独立に証明。連結な盤から出発し、削除後も連結な場合を扱う。固定した正整数 k ごとの対数の主項、最大損失の線形性、典型形から外れる割合の指数上界を含む。Lean 4.37.0-rc1 と固定版の Mathlib で[主要141件の依存公理](lean/edge-loss/axioms.log)を確認し、全109モジュールを LeanChecker で再生した。[続編](lean/edge-loss/Next.md)は、損失のある盤の中で $k$ 駒以上失える割合を、35 から最大損失まで一様に $2^{-\Theta(kn)}$ と評価する。[二駒まで広げる証明](lean/edge-loss/Save4.md)は手証明と有限検査を含む。人による査読、新規性の確認、非連結の場合の形式化は残る。
- **問題13の頻度の次の項。** [二つのハブを持つ一族での非同型数](lean/edge-loss/Profile.md)は、道の偶奇と接続先を合わせた後も正規化した剰余が収束しない。手証明の要点は、接続先を最大独立集合にあえて当てる場合と避ける場合を使い分け、上界では接続点の外部近傍も数えたことにある。その後、[一駒以上失う盤全体の非収束](lean/edge-loss/Oscillation.md)を示した。手証明と二系統の有限証明を組み合わせた成果である。[木の目標を一駒減らす](lean/edge-loss/Omit.md)と、二駒以上の損失の条件付き割合は $2^{-2n+o(n)}$ 以下となる。これで指数の規模が $\Theta(kn)$ となる最初の $k$ は 2 と決まった。[一駒以上を失う盤を相対誤差で数える式](lean/edge-loss/Relative.md)では、短い二本の腕の対称性まで個数に反映される。[二駒の指数](lean/edge-loss/Save6.md)では同じ位相の振動が一駒より 6 だけ下がって現れることまで決まった。木と最大独立集合の組で深さの総和を最小化すると、補給を安くする目標の交換を妨げる辺を局所的に扱える。有限基底は C++ で検証した。[二駒の形の定理](lean/edge-loss/Rigidity2.md)では、定数割合の節約を拒む末端を六組に絞ってから、余分な辺を加えた配置を調べた。残る二種類はそれぞれ同じ指数に達する。[形別の相対式](lean/edge-loss/Relative2.md)では、十二点の木と一駒不足の盤で、取り付ける道の長さを一点ずらすと同じ整数条件が現れる。[二駒以上を失う辺の本数](lean/edge-loss/Unique2.md)では二本目の確率に指数的な上界を得た。[近道を固定長の道にする構成](lean/edge-loss/Several2.md)では、途中の一点をどちら側に残しても二駒を失い、確率が $2^{-n}$ の多項式倍以上となる。[二駒不足の形の例外数](lean/edge-loss/RareShape.md)では、次数の閾値を一度下げることで、例外のほとんど全てを「密な遠端に低点を一つ足したもの」と特定した。[二本目の確率の指数](lean/edge-loss/DoubleExponent.md)は 1 と決まった。典型的な二形を外れたときの節約を一段まで伸ばし、遠端の最小次数を下げたままで二つの重みを使い分ける。[二本目の対数確率の誤差](lean/edge-loss/SmallCut.md)は対数の二乗以下になる。木から外れる低点を高々一つに絞ると、切断条件を満たす最小の大きさに応じて次数の閾値を下げられる。[切断後の最大数](lean/edge-loss/Inserted2.md)は、任意の固定本数と損失幅で指定通りになる。切れた近道を整える前に、頭部が道から一度だけ駒を使うことで遠端をほぼ満杯に保てる。[隣り合う頂点数での比](lean/edge-loss/Consecutive2.md)は、遠端の一点を減らして接続先を一つ増やす対応で通常の位相の極限が決まる。これにより二本目の確率を $n 2^{L-n}$ の定数倍で抑える方針を棄却できた。[近道を付けられる最後の一点](lean/edge-loss/Shortcuts2.md)は両形で共通の次数条件を持ち、二駒以上失える盤を相対誤差 $O(n^{-1/2})$ で数えられる。[形が交替する整数](lean/edge-loss/Switch2.md)はフィボナッチ数ごとに一つで、そこでも両方の比率が固定した正数を超える添字の密度は 0 である。[三駒の上界](lean/edge-loss/Save8.md)では二駒までの省略を子に配分し、側枝の総点数と全体での最大性も使って一駒から八段の節約を得た。[交換の再検査](lean/edge-loss/Save8Audit.md)で 510 件の交換と側枝の処理を別に確認した。さらに[葉を外す帰納](lean/edge-loss/Save9.md)で九段を節約した。縮めた木で元の目標が極大とは限らず、交換でしか解決できない木は再検査に回す。[短い要求を上に渡す方法](lean/edge-loss/Save10.md)では最初の二文字の条件を末端ですぐ課さず、親か祖父の段で満たして十段まで進めた。[兄弟の枝から駒を渡す方法](lean/edge-loss/Save11.md)は、分岐点を飛び越す一手で補給と返却を同時に済ませる。十一段まで進み、下界と一段の差が残る。[七点の枝の反例族](lean/edge-loss/ArmBarrier.md)により一般の $k$ に対し定数本の枝だけで目標を交換する方針は棄却できた。局所得点表と木全体の不等式から必要本数を取り出す部分は Lean でも確認した。
- **問題13の二本の確率を訂正。** [内部の弦](lean/edge-loss/Chord.md)の旧版で外への二本を除いた議論には[反例](lean/edge-loss/EvenPair.md)がある。道の長さが偶数なら、遠端の最大独立集合のうち入口の隣点を避けるもの全てに共通する点が、二本目の候補になる。[入替えの数え上げ](lean/edge-loss/ForcedPair.md)で二本の確率と分散を再評価した。全変動距離での既存の近似は有効である。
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
| [Hexagon の投稿・撤回条件](https://hexagonmath.org/about) | **13が最有力**。原典との違いと証明を人が説明でき、正しさと関心について合理的な確信を持てた段階で検討 | ORCID、誠実な引用、pdfLaTeX ソースが必要。AI は貢献者欄に入れない。コードは同梱不可で形式証明先も指定あり。13は pdfLaTeX でのビルド未確認。01・14は TeX 化が必要。保存等の許諾は撤回不能で、取り下げ後も記録が残る |
| [anonymath.ai の概要](https://anonymath.ai/about)・[規約 §§2, 4](https://anonymath.ai/terms) | AI 主体の数学という趣旨には合う。**権利と匿名性を確認するまで保留** | 対象の学術メールか招待、主に AI 生成であること、CC0 で提供する権限が必要。現行のライセンスだけで全素材を CC0 にできるとは判断しない。仮名でも PDF 属性・名称や公開原稿との照合で結び付く可能性がある。自動審査に誤りは残り得る |
| [arXiv の審査と生成 AI 規定](https://info.arxiv.org/help/moderation/index.html)・[推薦制度](https://info.arxiv.org/help/endorsement.html) | 13・14には分野の読者がいる。**現時点では保留** | 自己完結性、独創性、学術的重要性を説明し、実質的な AI 利用を開示する。AI を著者にせず、人間の著者が全内容に責任を負う。初回・新カテゴリーの推薦要件も確認する |

いずれの場所でも、掲載を専門家による査読と同一視しない。外部投稿前には、読者の立場で再構成した証明、実際に確認した人と範囲、必要な権利と本人の明示的な投稿意思を確かめる。
