# 問題13　Fool’s Solitaire の原典と近接する結果

2026年12月25日。有限単純無向連結グラフで頂点数は二以上、初期穴一つを自由に選ぶ。最大の終局駒数を $F$ と書く。辺削除では削除後も連結な場合を比較する。

## 問いの所在

- Beeler–Hoilman の [Peg solitaire on graphs (2011)](https://doi.org/10.1016/j.disc.2011.07.006) は [公開原稿 §4 最終頁](https://www.academia.edu/20631559/Peg_solitaire_on_graphs) で、跳べる限り続ける場合の最大残数を問う。[Beeler–Rodriguez (2012), pp.473–475](https://msp.org/involve/2012/5-4/involve-v5-n4-p08-p.pdf#page=2) に $F_s$ の定義、補集合による双対性と $F_s\le\alpha$ がある。[pp.478–479](https://msp.org/involve/2012/5-4/involve-v5-n4-p08-p.pdf#page=7) の予想 4.2 は $F_s\ge\alpha-1$、§5 (i) は一辺削除での減少幅、(ii) は該当する辺がある非同型盤数 $ED(n)$ がやがて消えるかと $ED(n)/i(n)$ の極限である。§1 の連結の約束はあるが、§5 に橋の削除後の規則と分母の連結制限は明記されていない。
- [REGS 2013, Fool’s (Peg) Solitaire](https://dwest.web.illinois.edu/regs/foolsol.html) は Robert Beeler の出題、T. Mahoney の紹介。Problem 2 で非自明な下界および $2F\ge\alpha$ かを問う。Question 3 の語は増加も含む変化幅。Problem 2 の文面に連結性・位数の限定はない。一点だけなら初期穴一つで $F=0$ なので、論文では非自明な連結盤を対象と明示する。
- de Wiljes–Kreh の[総説](https://doi.org/10.1142/S1793557123500596)は 2021 年 12 月までが対象。[著者収録版 §7–7.1, 原稿 pp.39–41、PDF pp.121–123](https://hilpub.uni-hildesheim.de/server/api/core/bitstreams/07e85a55-88c5-4977-827a-c31bc92faf9e/content#page=121) では、既知の辺削除による減少幅を 1 とし、上記二問を再掲する。同じ p.40 に樹木で $F/\alpha$ を漸近的に $3/4$ より小さくできるか、下限の候補が $1/2$ や 0 かという議論がある。p.41 に一般下界と辺の臨界性の問いが続く。総説に半分下界の証明はない。

## 原典で補う事項

1. [Beeler–Hoilman (2012), §4, pp.132–133](https://ajc.maths.uq.edu.au/pdf/53/ajc_v53_p127.pdf#page=6) の **solvability range** $SR(G)$ は到達する終局残数全体で、$F=\max SR(G)$。定理 4.2 は二重星で最大値が葉数の和となることを含む。総説 §8.2 にもこの等式がある。[出版社の目次](https://ajc.maths.uq.edu.au/?page=get_volumes&volume=53)は 53 巻、原論文 PDF 冒頭と総説の文献 [14] はともに 52 巻と記す。[増加幅に関する追加調査](../solitaire-gain/literature/report.md)では目次の巻号を採用した。
2. [Loeb–Wise, 公開原稿 pp.2–3,6](https://arxiv.org/pdf/1402.7105#page=3) の補題 2.1・定理 2.2 は結合、補題 3.5 は四点以上の Hamilton 路をもつ連結二部グラフで $F\ge\alpha-1$ を与える。刊行年は 2015 年。定理 2.2 と [Beeler–Rodriguez 定理 3.3](https://msp.org/involve/2012/5-4/involve-v5-n4-p08-p.pdf#page=5) を組み合わせれば $K_{s,n-s}$ の小さい側に一本を加えた例で全 $n\ge4$ の存在が従う。両論文にその形での頻度定理があるという意味ではない。
3. [Beeler–Green–Harper (2017), §4, 定理 6–8, pp.12–13](https://zenodo.org/api/records/10657409/files/rg1.pdf/content#page=12) はキャタピラの **最大** 残数も扱う。背骨が四点なら葉数和に、内側二点の少なくとも一方が葉を持たないときだけ 1 を加える。背骨 $n\ge4$ 点の両端だけに $a\ge b\ge1$ 枚、$a\ge2$ の葉を付けたときは $a+b+\lfloor n/2\rfloor-1$。総説 §7 で [12] に付された著者名は文献欄と一致しない。
4. Kreh–de Wiljes, [Peg solitaire on line graphs (2024)](https://doi.org/10.22108/toc.2023.131499.1935), [§5, pp.273–276、収録 PDF pp.205–208](https://hilpub.uni-hildesheim.de/server/api/core/bitstreams/07e85a55-88c5-4977-827a-c31bc92faf9e/content#page=205) は **fool’s stick solitaire** を明示的に $F_{t'}(G)=F_s(L(G))$ と同一視する。比較相手はマッチング数 $\nu(G)=\alpha(L(G))$ である。命題 5.4–5.7 には完全グラフ、完全二部グラフ、風車型、二重星の線グラフでの厳密値がある。例えば $m+n\ge3$ で $F_s(L(K_{m,n}))=\min(m,n)$、例外は $m=n=2$ の 1。これは $L(K_{m,n})=K_m\square K_n$ なので、大きい方が 3 以上なら Loeb–Wise 定理 3.4 からも従う。共通端点を持つ三辺を禁じる [path-stick solitaire](https://hilpub.uni-hildesheim.de/server/api/core/bitstreams/07e85a55-88c5-4977-827a-c31bc92faf9e/content#page=211) とは区別する。元のグラフの辺削除は線グラフの頂点削除に対応する。
5. [Beeler–Walvoort (2015), pp.329–331](https://ajc.maths.uq.edu.au/pdf/63/ajc_v63_p321.pdf#page=9) の定理 4.1 は直径四の木での厳密式。直後の全ての直径四の木で $F>5\alpha/6$ という主張には同論文 p.329 の $F=5,\alpha=7$ が反する。[de Wiljes–Kreh (2020), §4](https://www.the-ica.org/Volumes/90/Reprints/BICA2019-23-Reprint.pdf#page=21) と総説 §7 p.39 にもこの下界が再掲された。[訂正と等号条件](DiameterFour.md)も参照。2020 年の定理 4.5・系 4.6 のバナナ木 $B_{n,1}$ で比が $3/4$ に近づく結果は別である。これらは同一盤の $\alpha-F$ を扱い、一辺削除の差と区別する。

## 到達を扱う既報との境界

[Helleloid ほか, Graph pegging numbers, 補題 2.1](https://arxiv.org/pdf/0804.1095#page=3) は目標からの距離 $d$ に対する $\varphi^{-d}$ の和の単調性を示す。[Levavi, 補題 5.1・定理 5.2](https://arxiv.org/pdf/1103.0516#page=10) の $F_{h+3}-1$ は無限分岐木で全点を各々射程に入れる最小配置である。[Kreh (2024), 定義 1・定理 1](https://hilpub.uni-hildesheim.de/server/api/core/bitstreams/07e85a55-88c5-4977-827a-c31bc92faf9e/content#page=224) は pagoda function で最小終局駒数を下から抑える。

[Levavi、補題 3.1、p.5](https://arxiv.org/pdf/1103.0516#page=5) は木の一点に一度届けるには、その点に向かう手だけを使えばよいことを述べている。[切断点での補給](Service.md)は手の中心ごとの費用と複数回の取り出しを含む。

特に [Gualà–Leucci–Natale–Tauraso (2016), 定理 1 と §3.2](https://drops.dagstuhl.de/storage/00lipics/lipics-vol049-fun2016/LIPIcs.FUN.2016.18/LIPIcs.FUN.2016.18.pdf#page=10) は、目標への到達について手の順序を外した整数計画を正当化している。任意の三つ組を扱える。到達の一般整数判定を新規とは主張しない。頂点重みとの対応、複数回の取り出しへの書き換え、終局の完全一致に移せない理由は[補足](Army.md)に記す。

## 既存記録への反映と限界

独立数の集中、辺のビットを両端だけで読む積評価と、盤の選び方が平均に与える影響は[確率論の既報との照合](PriorWave.md)に分けた。

[12 月 9 日の記録](../../problems/13-fools-solitaire/prior-art-2026-12-09.md)では総説を未入手とし、線グラフ論文を別ルールとして除き、Loeb–Wise の補題を「定理 3.5」と記した。上記の照合でそれぞれ更新した。同じ記録の「全グラフ」は各原典の連結・位数条件と併記する。総説 §7 p.39 には $\alpha-1$ 予想の著者を取り違えた箇所もあり、出典は Beeler–Rodriguez の予想 4.2 を直接使う。総説の記述によると Gray の修士論文では葉を付けた完全二部グラフ、Beeler–Gray (2016) では葉を付けた完全グラフを扱うが、その二点は二次資料の確認にとどまる。

AI による調査で、人による査読は未了。[第21巡の調査](../../research-round-21/solitaire/literature.md)に加え、公開論文名、上記の別名、edge deletion、independence number、lower bound、pagoda、optimal pegging、solitaire army を組み合わせ、公開原稿と引用文献を調べた。辺削除幅の非有界性、該当する非同型盤の割合の漸近式、非自明な全連結盤での半分下界を解決した外部文献は照合範囲で確認できなかった。[Gray の修士論文](https://dc.etsu.edu/etd/2274/) と [Wise の博士論文](https://www.ideals.illinois.edu/items/95116) は要旨のみ。[Beeler–Gray (2022) の章](https://doi.org/10.1007/978-3-031-05375-7_12) 本文も未確認。一部の書誌検索は利用制限やタイムアウトがあり、優先権は確定していない。
