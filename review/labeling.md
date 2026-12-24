# 14　良い辺ラベルの極値と平面グラフの再評価

2026-12-24 時点の公開版 `05f4401` を AI が再読し、計算を追試した。今回補った証明と従来の結果を区別する。人による査読と先取権の確認は未了である。

**最も推すのは第16巡の構成から得られる極値関数の第2項。** [Araújo・Cohen・Giroire・Havet（ACGH）、p.2512](https://www-sop.inria.fr/members/Frederic.Giroire/publis/2012-DAM-good-edge-labeling.pdf#page=11) には異なる二つの問いがある。Problem 34 は最短閉路長5以上のすべての平面グラフで良い辺ラベルが存在するか。こちらは未解決。Problem 37 は任意の $n$ 頂点単純グラフで良い辺ラベルを許す最大辺数 $f(n)$ を問う。こちらは第2項まで決まり、多くの頂点数で等号を得た。全 $n$ の厳密値は残る。

| 評価 | 成果 | 確かさと既報性 |
|---|---|---|
| S　独立論文を強く推す | 一様な平方根誤差、整数・半整数での達成、完全伝達と加算ゲームへの系 | 構成と誤差評価を紙上で再検証。上界の式自体は既報から直ちに出る。下界と第2項の初出は未確認。 |
| A　共有したい | 2の冪の内側の対数二乗誤差、両端付近のより強い上界、順逆の通話をつなぐ方法 | 一般証明に加え構成と数値を再生。照合した先行文献で同等の結果を確認できなかった。 |
| A　共有したい | 平面グラフの局所配置を除くための辺カットの補題群 | 厳密な仮定の下で Lean 検証済み。先行するマッチング・カットと型付き部分グラフからの拡張。 |
| B　研究ノート | 小さい $n$ の表、未到達対が少ない場合、立方体の変形、13頂点の別検算 | 強い有限証拠と短い一般補題が混在。10頂点の否定解は公表済み。 |
| C　探索記録 | 貼り合わせ、放電法の配置ごとの検査、構成を限定した探索 | 固定した対象で再現。平面性を課した全称問題への距離は測れない。 |
| D　訂正対象 | 切断補題の要約、延長不能の主張の量化 | 以下に小さい反例と修正法を記す。Lean の定理の仮定は保たれている。 |

## S　どの $n$ でも主要項の次まで決める

良いラベルとは、各順序付き頂点対について辺ラベルが非減少の単純道が高々1本であること。$K=\lfloor\log_2 n\rfloor$、$U(n)=n(K-1+n/2^K)/2$、$t=n/2^K$ とする。[Mehrabian・Mitsche・Prałat（MMP）の定理1](https://arxiv.org/pdf/1211.2641#page=2) は、$0,\dots,n-1$ の二進表示中の1の総数を $b(n)$ として $b(n)\le f(n)\le(n/2)\log_2 n$ を与える。[同 §3、pp.9–10](https://arxiv.org/pdf/1211.2641#page=9) が検討を促す第2項に対し、[第16巡](../research-round-16/graphs/balanced-gossip.md) の結果は

$$
\frac n2\log_2 n-f(n)=\frac n2(\log_2 t-t+1)+O(\sqrt n).
$$

上界 $U$ は[原論文の途中式、p.5](https://arxiv.org/pdf/1211.2641#page=5) に偶数の場合がすでに現れる。$2f(n)+n\le f(2n)$ と $U(2n)=2U(n)+n$ から全 $n$ に従う。[系2、p.3](https://arxiv.org/pdf/1211.2641#page=3) を参照。従って独立発表の柱は**上界に近いグラフをすべての頂点数で作ること**である。$n$ で規格化した差は2の冪で0、$t$ が $1/\ln 2$ に近づくと最大の極限値を持つ。

**達成の仕組み。** 同値のラベルを細分し、各辺を時刻順の通話とみなす。両端が持つ情報源の集合が通話前に互いに素であれば、情報は同じ人に二度届かない。$n=m\ell$、$m$ 奇数、$\ell$ は2の冪として、$m\le\ell$ なら各 $\ell$ 人の $m$ 組がそれぞれ内部で全情報を共有した後、ほぼ同じ深さの $m$ 葉の二分木に人員を割り振る。組番号を循環させた $m$ 本を使うことで、人員の総需要は葉の重みの和が1であることから各組ちょうど $\ell$ 人となる。どの通話にも重複がなく、総通話数は $U(n)$。$\ell<m<2\ell$ では[半整数の場合の巡回マッチング](../research-round-16/graphs/half-integral-gossip.md)で奇数回現れる辺を1本にでき、半回分だけ失う。以上で $2U(n)$ が整数の全場合が尽きる。[分母4の場合](../research-round-16/graphs/quarter-gossip.md)は $n=\ell(2\ell+1)$ で床に達する。他の奇数 $h$ での $n=\ell(2\ell+h)$ の構成には一般の最適性の主張はない。

**今回の改善。** [英語草稿 §5](../research-round-21/labeling/gossip.md) では $0\le U(n)-f(n)\le12\sqrt n$ の定数を **3** に下げた。$x=n/2$、$w$ を $\sqrt x$ 以上の最小の2冪とする。$a$ を $x$ に最も近い $w$ の倍数に取ると、$n\ge128$ では $a\le w^2$ なので達成可能で、$a$ と $n-a$ の間の開区間に2冪はない。ここでは $U$ は凸。二つのグラフをマッチングでつなぐと、$D=U-f$ に対し $D(n)\le D(n-a)+|x-a|$ が得られる。$n-a\le9n/16$ と $|x-a|<\sqrt x$ で帰納できる。定数の最善性は分からない。

**隣接分野との関係。** [West（1982）、pp.418–419](https://dwest.web.illinois.edu/pubs/nodup.pdf) は全員が全情報を得ることを要求し、通話数を減らす構成と Lenstra らの再帰を記す。[Miklós・Newman・Seress・West（1988）、pp.266–267、定理1](https://www.dwest.web.illinois.edu/pubs/addgame.pdf#page=2) は全員に一度ずつ届く通話列の**最大**長 $k(n)$ と、サイズだけを $(a,b)\mapsto(a+b,a+b)$ で動かして全員が $n$ になるまでの最大長 $h(n)$ を区別し、$h(n)\le(n/2)\log_2 n$ を示す。今回、2冪を節点に対数を線形補間した凹関数 $v$ について $2v(a+b)-v(a)-v(b)\ge2$ から $h(n)\le U(n)$ を得る。整数上界に達する構成では全員が全情報を得るので、同時に $k(n)=h(n)=f(n)=U(n)$ が従う。半整数構成では1組の情報が1班に届かず、同じ議論は適用できない。

**A　内域での改善。** [第16巡の整数流の構成](../research-round-16/graphs/interior-gossip.md) では、$t$ を $(1,2)$ の任意の固定閉区間に制限すると $D(n)=O((\log n)^2)$。桁ごとに小さな組を作り、各組の選択確率と総重量を保って二分木を混合する。共通の乱数で丸めれば台と各木の節点がともに $O(\log n)$。流量に整数の上限と下限を課した上で、各節点で余った人も親へ送り、通話の損失を節点当たり1未満にできる。端点に近づくと定数が発散する。短い本論から分けた発展節に向く。

## A　上界を整数に切り下げても達しない場合

[第16巡の中央の通話](../research-round-16/graphs/central-call.md)・[不足の個数](../research-round-16/graphs/central-deficit.md)・[重みによる強化](../research-round-16/graphs/central-quadratic.md) は $N=2^k$、$n=N+r$、$r\ge2$、$4r^2\le N$ で $U(n)-f(n)\ge n/(8N)>1/8$ を示す。特に $k\ge4$ で **$f(2^k+2)=k(2^k+2)/2$**。下界は Knödel グラフの最初の $k$ 巡で達する。一般の $r$ に対しては床を1下げられるかどうかに小数部分が効く。

[第19巡](../research-round-19/geometry/handoff-14.md) は2冪の下側で $f(2^k-2)\le k2^{k-1}-k-3$（$k\ge5$）。[第20巡](../research-round-20/geometry/bound14.md) は $r=2^{m-1},\ n=4r^2-r,\ m\ge3$ で $f(n)\le mn-r-1$。従って $71\le f(30)\le72$、$f(62)\le183$、$174\le f(60)\le175$。特に60頂点では MMP 定理1の床177、同論文の貪欲評価176、今回175の三段階を区別したい。30頂点の[巡回構成の不成功](../research-round-19/geometry/cyclic14.log)は72辺の不存在を示さない。

要点は、同じ通話の手前と後の履歴を自由に接続しても、始点・終点の一意性を失わないこと。第20巡の長過ぎる履歴の重複計数を点検した。深さ $2m+j$ の履歴で中央に使える位置は $m+1,\ldots,m+j$ の高々 $j$ 個。総負担 $j2^{-j-1}$ は $2^j\ge j+1$ により当該履歴の不足以下である。この論法は各回の情報の個数だけを見る評価を超える。[Klein、系6.1、pp.12–13](https://arxiv.org/pdf/2612.04841#page=12) の $q(n)\le f(n)$ によりこれらの上界はブリュア順序のブール区間の最大次元にも移る。下界を移す逆向きの主張は得ていない。

## B　厳密な小例をどう位置付けるか

- [Open Math OS 第11巡 §§2, 3A](../research-round-11/os-results/side-questions-graphs-geometry/proof.md)・[10頂点の具体例](../research-round-11/edge-labeling/handoff.md)・[第15巡の Lean](../research-round-15/lean/Problem14_GoodEdgeLabeling.lean)。10頂点16辺と11頂点18辺のラベルは再現できる。$f(10)>b(10)$ は [Klein、例6.2、p.13](https://arxiv.org/pdf/2612.04841#page=13) に明記され、倍化と2冪の厳密値も MMP から出る。研究メモの日付だけで優先権を判定しない。[第16巡の12人の伝言](../research-round-16/graphs/small-extrema.md)は West の21通話から頂点を削って10・11の下界を与える。9頂点14辺なら貪欲下限が81で全員完了を強制し、完了者は最後の通話で対になるので不可能。これだけで最小反例が10頂点と分かる。[9頂点の Lean](../research-round-16/graphs/README.md) は3グラフごとの不可能性を扱い、同型類の網羅性には別に列挙器を使う。
- [13・14頂点](../research-round-16/graphs/thirteen.md)は $f(13)=22, f(14)=25$。従来の13頂点の証明は nauty で98,178類を生成し、残した3,509類に対して閉路長6以下の矛盾証明書を検査する。今回、下記の別法で外部ソルバーへの依存を外した。14頂点26辺なら次数3以下の点を除いても13頂点23辺以上になる。両方の下界は超立方体の初期部分から出る。
- [サイズの逆算](../research-round-16/graphs/size-extrema.md)と[第18巡](../research-round-18/geometry/handoff-14.md)では $n=17,21,23,27,31$ の値が順に $33,44,50,62,75$。31頂点76回なら受信未完了者は1人で、その人が9件以上欠く。通話順を逆転すると全員に届かなかった情報源も1人に限られ、矛盾する。2種類の逆算を再生した。35頂点は87または88のまま。
- [未到達4対の分類](../research-round-16/graphs/four-missing.md)は奇数 $n\ge7$ で未到達対の最小が4、そのとき辺数は必ず $2n-5$。[立方体の改変](../research-round-16/graphs/cube-surgery.md)は最適な2冪頂点の通話列から一部を消し、残った順序を保って1人足すとき純増は高々1という階数の議論。いずれも追加条件に数学的内容がある。

### 今回の別検算　13頂点を最初の通話の情報で絞る

**命題。13人の重複のない通話列は23回に達しない。** 23回以上なら先頭23回だけ残す。最初に通話した2人の元情報は以後必ず一緒に現れる。各人の知識を総数 $s$ とその2情報を持つかどうかのビット $p$ だけで記録する。$1\le s\le13$、$0\le s-2p\le11$。時刻1の状態は $(1,0)$ が11個、$(2,1)$ が2個。その後の通話では二人の記録を成分ごとに加え、同じ和を二人に渡す。情報の重複をすべて検出する必要はない。この必要条件で候補が消えれば十分である。

上の $v$ の8倍を $V$ とすれば、毎回 $\sum V$ は16以上増える。$V(13)=29$ で、時刻23の不足は $13\cdot29-16\cdot23=9$ 以下。1から13までの $V$ の傾きは1以上なので $\sum(13-s)\le9$。この範囲の終端多重集合をすべて作る。

時刻1の二種類の記録以外で最大サイズのものを一つ選ぶ。その生成後に一方でも使われたら、より大きな記録が最後まで残る。従って同じ記録が2個残っており、生成した通話は末尾に移せる。2個を除き、成分ごとの和がその記録になる二つの入力の全候補に戻せばよい。時刻 $t$ で $\sum V<16t$ なら棄却してよい。[検算器](../research-round-21/labeling/check13.py)では終端300候補のうち時刻1まで戻せるものは **0**。正例として4次元立方体の最初の13点から作った22回の全接頭辞が同じ逆算を通った。これは一般の極値表の証明を置き換える主張ではない。

## 平面グラフで何が残るか

**既報との境界。** [ACGH、補題11、系15・18、pp.2507–2508](https://www-sop.inria.fr/members/Frederic.Giroire/publis/2012-DAM-good-edge-labeling.pdf#page=6) はマッチング・カットの両側からの合成、最大次数3以下で三角形と $K_{2,3}$ を含まない場合、最短閉路長6以上の平面グラフを扱う。[Bode・Farzad・Theis（BFT）、定理1.2、p.2](https://arxiv.org/pdf/1109.1125#page=2) は最短閉路長5以上で平均次数3未満の極小反例を排除する。平面性だけではこの次数条件を保証できない。[Bonsma](https://doi.org/10.1002/jgt.20390) は最短閉路長5の平面グラフでのマッチング・カットの判定困難性を示す。[新しい計算量論の研究](https://www.sciencedirect.com/science/article/abs/pii/S0022000025001345)も確認したが、Problem 34 の一般解答は今回の調査で見つからなかった。

**A　合成補題。** [最初の集中研究](../sprint-p14/sprint_report.md)の [Lemma 3](../lean/problem14-cut-reductions/Lemma3.lean)、[3B・3C](../lean/problem14-cut-reductions/Lemma3BC.lean)、[型2を残す合成](../lean/problem14-cut-reductions/Type2Absorption.lean)と、[次の集中研究](../sprint-p14-d3/sprint_report.md)の[5区間を使う合成](../lean/problem14-cut-reductions/EdgeSplitType2.lean)は一般の十分条件として価値がある。[BFT、定義4.12、補題4.13、pp.14–17](https://arxiv.org/pdf/1109.1125#page=15) の型付き部分グラフを引き継ぎ、外部の1点に複数の境界点をつなげられる条件を与えた。内部の型0・1に接する辺を残す誘導性などを明示する必要があり、BFT 全体の無条件な一般化という表現は強すぎる。

**D　報告文の二箇所。** [第2の集中研究の証明記録](../sprint-p14-d3/proof_delta3_complete.md)について、再評価前の版で次の差があった。

1. §2.1 の「同じ外部点に接する境界点の間に単調道がない」だけでは、切断辺をすべて高く置くには足りない。[形式定義](../lean/problem14-cut-reductions/Lemma3.lean#L22)は、**内部の同じ始点から両方に増加道で届かないこと**を要求する。内部の3辺の道のラベルを順に $2,1,3$ とする。両端間は単調でないが、第2頂点から両端へ届く。両端を共通の外部点へラベル $4,5$ で結ぶと、外部点への増加道が2本できる。これは要約をそのまま使う危険を示す。
2. §2.3 の「3辺の道への任意の順位付けを外部グラフ全体で良く延長できる」という推論には根拠が要る。一様な延長法の否定には次の例で足りる。外側を6閉路 $0,1,2,3,4,5,0$ とし、順に $1,3,5,2,4,6$ を与える。極小が2本なので良いが、$0$ から $3$ へも $3$ から $0$ へも既に増加道がある。$0,6,3$ の道を足せば、元の順序を保つどの挿入も少なくとも一方の向きに2本目を作る。新グラフは平面で最短閉路長5。6閉路と追加2辺の順に $1,2,4,6,5,7,8,3$ と付け直せば良い。固定した外部順序を保つことの限界が分かる。個別の残存配置すべてで延長不能という結論は出ない。両節を訂正し、[全56挿入と再ラベルの検査](../research-round-21/labeling/check_cuts.py)を追加した。

**C　放電法と探索。** [第2の集中研究 §1.2、§4](../sprint-p14-d3/proof_delta3_complete.md)には未処理の3群のほか、部分グラフに移ると最小次数3を保たない問題が残る。仮に3群を閉じても、直ちに最小次数3以上のクラスだけで帰納はできない。検査した弦と境界分割、単一の頂点同一視、外部グラフの無作為試験、全平面埋め込みの網羅性は別々に扱うべきである。先に帰納仮定を明文化し、必要な境界条件を保存する配置だけ抽出したい。

[第1巡](../research-round-1/13-16/results.md)の指定2点の制約から始まり、[第2巡](../research-round-2/geometry-graphs/report.md)・[第3巡](../research-round-3/graphs-geometry/report.md)で二端子64件、[第4巡](../research-round-4/geometry/14/proof.md)で三端子136件を処理した。[第6巡](../research-round-6/geometry/README.md)の49頂点例で[第7巡](../research-round-7/geometry/README.md)・[第8巡](../research-round-8/geometry/README.md)は順序の混合を端子比較105通りへ落とした。[第9巡](../research-round-9/geometry/README.md)の固定順序で失敗した3配置も、[第10巡の比較一つの変更](../research-round-10/geometry/README.md)または[片側の互換](../research-round-10-nov29/geometry/README.md)で良くなる。[第12巡](../research-round-12/candidates-12-16.md)の14Aは条件付きの併合、14Bは木幅3の候補、14Cは高次数点の独立性を仮定する候補。[第14巡](../research-round-14/README.md)は14Cの7頂点まで、[第15巡](../research-round-15/geometry/README.md)は次数の二重計数からマッチング・カットを得る別の十分条件である。最後の条件がカット後に保たれる証明はない。

## 検証範囲と再現

リポジトリ直下から CPython 3.12.16、Apple Clang 21 で追試した。新しい検算は次の通り。

```sh
python3.12 -B research-round-21/labeling/verify_gossip.py
python3.12 -B research-round-21/labeling/check13.py
python3.12 -B research-round-21/labeling/check_cuts.py
```

1〜65,536 の算術と520例の通話を正逆で確認し、13頂点の終端候補を再計算した。第1〜4・6〜10巡の上記リンクの Python 検査、[第11巡](../research-round-11/edge-labeling/handoff.md)の2検査、[第14巡 C++](../research-round-14/check14.cpp)、[第15巡の9・11頂点](../research-round-15/graphs_geo/p14_n9_and_f11_verify.py)と[次数分布](../research-round-15/geometry/faces14.py)も再生した。第16巡は各節末のコマンドで整数・半整数・分母4・内域・中央の通話・未到達4対・立方体の変形・サイズの二つの逆算を実行し、[第18巡](../research-round-18/geometry/gossip31.py)・[第19巡](../research-round-19/geometry/short14.py)・[第20巡](../research-round-20/geometry/bound14.py)も再計算した。第16巡の [Lean 上界](../research-round-16/graphs/dyadic-lean.md) は定理の型と保存ログを照合した。指定された Mathlib で2モジュールを再構築し、公理検査の出力がログと一致した。従来の13頂点の SAT 証明書の再生成はしていない。

集中研究の個別検査は各再現手順にある `clang++ -O2 -std=c++20` を使用した。[第1の手順](../sprint-p14/REPRODUCE.md)の `verify_spherering_l3.cpp` と `verify_h12_lemma3.cpp`、[第2の手順](../sprint-p14-d3/REPRODUCE.md)の `p14d3_ledger_audit.py`、`p14d3_ledger_check_b1strong.cpp`、`p14d3_gap24_leftovers.cpp` を再現。H12 の106件、B1 の380件、型2を含む414件と1,089件で失敗0を確認した。これらの件数は列挙した入力に限る。先行照合は公開論文・プレプリントと good edge labelling、unique-path labeling、NODUP、addition game、matching cut 等での公開ウェブ検索の範囲である。
