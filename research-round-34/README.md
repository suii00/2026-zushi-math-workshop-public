# 第34巡　指定根の五倍評価と通常の直線文法

2026年12月31日開始、2027年1月1日更新。[前巡の結果](../research-round-33/README.md)からの続き。研究の途中で検証を終えた項目を収録する。新規性と重要性は数学的な正しさとは分けて扱う。AI による証明・計算・照合で、人による査読は未了である。

## 1　問題13から派生した全根の問題

[原問](https://dwest.web.illinois.edu/regs/foolsol.html)では最初の一穴を自由に選ぶ。二点以上の半分下界には[外部の公開証明](../lean/solitaire-half-audit/README.md)がある。ここでは $n\ge2$ 点の有限単純無向連結グラフで、根 $x$ を先に指定して全点占有から始める。相異なる三点の道で $110\to001$ と跳ぶ通常手 O、根への補給 C、根の単独除去 D、占有された隣点と根の同時除去 U、根から隣の穴への移動 L を許す。C だけが無料である。独立配置までの費用の最小値を $m$、D を使わず最後に根も空にする場合を $b$ とする。

独立数を $\alpha$、最小頂点被覆数を $\tau=n-\alpha$、最大マッチング数を $\nu$ とする。$d=m-\tau$ と置くと、[指数](../lean/edge-loss/Slope.md)は $1/\gamma=\sup_{G,x}d/n$。[自由成分の出口を五本まで数えた評価](root/FiveContacts.md)は $64d+19\le17n$、五点の等号例を合わせて $64/17\le\gamma\le5$ である。全盤の $5d\le n$、$\nu=\tau$ 全体での同じ不等式、[一穴と二穴の (P)](../research-round-33/pairs/Four.md) はいずれも未決。

|問い|今回の答えと根拠|
|---|---|
|一つの根を選べれば十分か|[根の複製と細分](root/Subdivide.md)。$\nu=\tau$ でも全盤でも $\min_p b(G,p)\le\tau+n/5+O(1)$ は全根の五倍評価と同値。さらに、根を避ける最大独立集合があるときは中心への接続を二辺にして一枝当たり半手以上を得る。|
|指定根を空にする追加費用はどこまで下げられるか|[三手が必要な木](counter/Cost.md)。$0\le b-m\le3$、全ての $n\ge11$ で木でも上端に達する。$b$ の予算超過だけでは $m$ の反例にならない。|
|黒い終駒一個に一律半手を払えるか|[二つの木の族](matching/Half.md)。全根で線形の不足が起きる。[衝突を見て手を替える](matching/Switch.md)と、基になった二族では黒点間の任意の辺追加後も五倍評価が成立する。|
|複数の細分木を中点どうしで結ぶとどうなるか|[白黒間の森](matching/Forest.md)。全根で $5d\le n-1$。中点を根にすれば $5(b-\tau)\le n-2$ で、空の組の評価と二流入を同じ手順で満たす。[各木に黒い葉を一枚まで許す拡張](matching/Leaf.md)も成立。|
|交互偶閉路や外部成分はどう扱えるか|[細分木と純粋な交互偶閉路の混合](matching/Mixed.md)で五倍評価が成立。[外部に奇閉路を任意個付けた族](matching/External.md)では $\tau-\nu$ が無限に増えても成立する。|
|一般下界をどう上げるか|[七点の接点を結ぶ短い迂回](root/Seven.md)で小成分の数を抑え、[三点と五点の成分で一駒を確保](root/SmallBox.md)する。[係数計算](root/SmallBox.lean)は Lean。|
|点によって終駒を数えずに済むか|[部分得点への帰着](paired/Weighted.md)と[有限検査](paired/SignedCheck.md)。[一穴](paired/Single.md)、[複数穴](paired/Several.md)、[枝の二択](paired/Return.md)を同時帰納で証明。[指定辺での三つの和](paired/Delta.md)は $\alpha+\delta_2$ 以上。|
|七点と五点の接点がどう効くか|[七点三接点](root/MarkedPort.md)と[二局の和との結合](root/Combined.md)で $394/105$、[五点一接点](root/Five.md)で $274/73$。[五点の係数計算](root/Five.lean)は Lean。|
|どこまで成分を取り出せるか|[五点二接点](root/TwoContacts.md)、[交互路での交換](root/Exchange.md)、[対応した成分](counter/Attached.md)、[七点四接点](paired/Inner.md)、[橋のない盤の一般定理](paired/Four.md)を経て、[独立数による分類](root/Charges.md)で $109/29$。[係数と余裕](root/Charges.lean)は Lean。[任意の自由成分で二駒を数える方法](paired/BoxMark.md)もある。|
|出口を五本まで数えるとどうなるか|[四本までの評価](counter/Port.md)から[九点五接点の入口指定](root/Nine.md)、[対応した五点の同期](paired/FanPort.md)と[五点三接点](paired/FiveFan.md)で [下限 $64/17$](root/FiveContacts.md)。[係数計算](root/FiveContacts.lean)は Lean。|
|出口ごとの枝の本数制限は外せるか|[二駒の同期](paired/Sync.md)と[逆向き](paired/SyncB.md)、[四つの出口](paired/Quad.md)から[枝の合成](paired/Fan.md)と[逆向き](paired/FanB.md)を得た。[五点を残す完全マッチング](paired/PairedCore.md)では十九点以上の非完全な成分に出口の数を問わず一つの印を得る。|
|二つの穴を先に指定してもよいか|[任意の穴集合からの下界](paired/Holes.md)は、最初に駒のある部分の独立数を使う。|
|黒の白い隣点の数はどこまで増やせるか|[各木で例外一点まで](matching/Hub.md)なら無制限。全黒根で U、UL、UCU のどれかで根を空にできる。[長さ四の枝を二本ずつ加える別の定理](matching/Arms.md)もある。|
|複数の分岐や反復する枝を扱えるか|[分岐が一本道上の木](matching/Route.md)と[森](matching/Routes.md)、[黒点への枝](matching/Branches.md)と[白い内点への枝](matching/Interiors.md)、[任意の盤への六点・二十点の接続](matching/Graft.md)、[次数二のない木の細分](matching/NoTwo.md)を扱った。|
|白点を共有する閉路を扱えるか|[交互偶閉路の取り付け](matching/Bouquet.md)で全根の五倍評価。白葉では長さに条件があり、[別の検査](root/Rings.md)で条件外も一部確認した。|
|何点から反例があり得るか|[二十二点の全検査](counter/TwentyTwo.md)と[独立な標本検査](root/Sample.md)、[二十三点の全検査](counter/TwentyThree.md)。前巡と合わせ二十三点以下の全ての根で成立。|
|白い穴を一対一で割り当てた黒駒は何割残せるか|[四分の一](root/Share.md)、[七分の二](counter/Third.md)、[十七分の五](counter/Three.md)、[四十七分の十四](counter/Surrender.md)、[有向閉路の条件](counter/Cycles.md)を経て一般に [137分の41](counter/Partial.md)。|
|複数の接続点での反復損失が等号になるのはいつか|[十六点以下での四通り](counter/Fans.md)。巡回八組の等号と最小手数の等号にも一致する。|
|反復損失の最大と次点の差はどれだけか|[サボテンでは $1/15$](counter/CactusGap.md)。価格も一意で、[次点の形への辺追加](counter/ZExtensions.md)では分類から外れると差が $2/5$ 以上になる。|

各稿に仮定、検算器、実行手順、期待する出力を置いた。次は同じ木での分岐と分岐の間の次数二の点を同時に扱うこと、出口に付く子をまとめて自由成分内の二試行と合わせることを調べる。

## 2　独立テーマ

[通常の直線文法の論文草稿](grammar/Paper.md)は問題13を前提としない。長さ $N$、長さ $h$ の連続部分語が各 $h$ で高々 $Ch$ 種類、$2\le C\le N$ とする。第33巡の主張である通常規則数の最悪最小値
$$
 \Theta\!\left(C\lambda^2/\log_2(1+\lambda)\right),\qquad
 \lambda=1+\log_2(N/C)
$$
を再構成した。使用文字数を指定した場合の上下界も含む。[円周上での反復の比較](grammar/Periodic.md)は反復回数二から成立し、[条件付き期待値による順位の選択](grammar/Ordering.md)で乱数なしの線形時間構成を得る。

さらに[長い記号の両端を使う分割](grammar/BalancedParse.md)と[釣り合った冪の生成](grammar/BalancedPowers.md)により、[全ての二項規則で子長比を八以下にできる](grammar/Balanced.md)。[既報の連結法の適用](grammar/Join.md)で比は $1+\sqrt2$ 以下、高さは $2\log_2 N$ 以下となり、構成時間と最悪サイズの漸近評価は変わらない。

補助表を使わない結合については[比 $7/3$](grammar/Thirds.md)と[独立の有理数証明書](grammar/ThirdsDual.md)がある。さらに[各記号の区間を先に共有する変換](grammar/Grid.md)で最小の一律上限である比二に到達した。

[差を制限する場合の論文草稿](grammar/Difference.md)では、親の長さ $t$ ごとに子長差を $Lt^\theta$ 以下とする。固定した $L\ge1,\ 0\le\theta<1$ に対して最悪規則数は $\Theta_{L,\theta}(C^{1/(2-\theta)}N^{(1-\theta)/(2-\theta)})$。文字種数 $\sigma$ も指定すると $N/\log_\sigma N$ で頭打ちになる。

[旧証明の点検と文献照合](grammar/Audit.md)に既知の下界、反復を一規則とする文法との違い、別の分割で強化が破れる例、先行研究の範囲を記した。[構成・復号の追試](grammar/Verify.md)は有限の検査である。初出は未確認で、S 確定なし。
