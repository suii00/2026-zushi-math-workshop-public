# 問題13　階数四以下の全盤を覆う共通の 19,916 表

2026年12月28日。[階数四の上界](RankFourAll.md)で場合ごとに作った手順を、さらに大きい盤で使えるよう一つの族にまとめる。特に、独立数の変化と終点の制限を同時に必要とする橋の両側に、階数四以下の任意の盤を置ける。

## 1　主張

有限単純無向連結グラフ $A$ は二点以上で、一点 $x$ を指定する。点数 $n$、独立数 $\alpha$、閉路階数 $\beta=|E|-n+1$、ビット $t=\alpha-\alpha(A-x)$ とする。満杯から始める。相異なる三点の道に沿って駒・駒・穴を穴・穴・駒に変える跳躍のほか、根で C（埋める）、D（空ける）、U（隣点と共に空ける）、L（隣点へ移る）を許す。空の点だけを埋め、占有点だけを空ける。独立配置まで C 以外を一手とする最少手数を $m$、[一成分の評価](Slope.md)を $d=m+\alpha-n$ とする。

根操作の語を指定して残せる駒数 $g$ の最大値に対し $f=n+5(g-\alpha)$ とする。値がないときは $-\infty$。[階数三の表](RankThreeTables.md)と同じく、十七語で根の終点不問と根空の二欄、さらに指定した二欄の和六つを使う。表は $t$ と四十欄の下界からなる。ある一つの表が盤を覆うとは、ビットが一致して、四十欄全てが盤の実際の値以下になることをいう。同じ盤の別の欄には別の手順を使える。手数は $n-g+\#\mathrm C+\#\mathrm L-\#\mathrm U$ である。

**定理（計算機援用）。** $\beta\le4$ なら、下記の 19,916 表の少なくとも一つが $(A,x)$ を覆う。内訳は $t=0$ が 10,392 表、$t=1$ が 9,524 表である。各表は一語または二語の和で $5d\le n$ を保証する。表の最小性や、どの表も実際の盤で必要なことは主張しない。

## 2　どの表を合わせるか

[階数四の分類](RankFourAll.md)と同じく、根から 2-コアに初めて入る点を $p$ とする。そこまでの橋を外し、$p$ の成分を $G$ とする。$G-p$ の成分 $H$ ごとの接点数を $c_H$ とすれば
$$
                   \beta(G)=\sum_H(\beta(H)+c_H-1).
$$
下の各族には $p$ を根とする場合と、外した橋を任意の木とともに付け直す場合の両方を含める。二つの根付き盤を両根間の一辺でつなぎ、左の根を残す操作を $M$ とする。後者に必要なのは、木 $T$ を左に置いた $M(T,\cdot)$ による帰納である。

1. [橋の列](CactusBridgeChain.md)の 12,172 表は[階数三の表](RankThreeTables.md)を全て覆う。この中には、$G-p$ がサボテンの森の場合、また[橋で進み閉路を一つ経由する場合](LoopPath.md)のうち、同稿から階数三の表に取り込んだものも含む。階数四でサボテンでない唯一の成分 $H$ が $c_H=1$ で、$P=G-V(H)$ がサボテンなら、階数三以下の $H$ の表に $P$ と木を左から付けてこの族に入る。
2. [サボテンと θ 型の積](ThetaProducts.md)の 4,168 表を加える。サボテンでない成分が二個なら両方が θ 型に木を付けたもので、各接点数は一。上の $c_H=1$ で $P$ がサボテンでない場合も $P,H$ はともに θ 型に木を付けたものである。いずれもこの積の族に入る。
3. 残る成分 $H$ は一個である。階数二なら[θ 型への二・三接点](ThetaContacts.md)を使う。同じ親を持つ二葉で接点数二のときにも同稿の二葉の表を使える。階数三なら接点数二であり、[入口が必須](MandatoryEntry.md)、[一方が任意または切断点](OptionalEntry.md)、[二組の接点](PairedContacts.md)、[サボテンへの接点](ContactSets.md)、[葉の親が異なる](LeafParents.md)、[親が同じ](LeafTwins.md)、[葉と次数二](MixedLeaf.md)、[次数二の二点](CyclePair.md)、[除去して非連結](SplitPair.md)で尽くされる。前の別の検査に帰着した場合を含め、[一つずつ外す方法](PeelContact.md)、[広い接点](WideContacts.md)、[三接点](ThreeContacts.md)、[分岐点の隣](TricyclicContact.md)の最終族も合わせた。

ここで取り出すのは、出発候補を覆い、橋の付け直しについて検査を終えた族である。中間の切断で仮に用いたビットは取り出さない。完成時のビットは根を除いた真の独立数の差を表す。異なる上側打切りを使う検査器もあるが、残した各値は同じ量の下界なので並べてよい。

[橋の道の検査](stem_groups.hpp)では固定した族全体、[従来の橋の検査](check_tricyclic_contact.cpp)では土台と追加族を別々に取り出す。コンパイル時の指定があるときだけ標準エラーに出力する。二点以上で満杯から空語のまま独立配置に達することはないので、空語の欄が有限な表を除く。同一の表を一つにまとめた 54,745 表から、ビットが同じで全欄が弱い方を残す。[統合検査](check_rank_four_tables.cpp)で、残った全表の手数保証と、統合前の全表の被覆を確認した。従って各盤に対する四十欄の下界は有効なままである。統合の後に両側とも任意の表を使う積で閉じることまでは要しない。

## 3　再現

このディレクトリで C++20 と Python 3.12 を使い、アサートを有効にする。計算は逐次に実行できる。初めの四本は既報の表を用意し、続く十四本は第2節の各場合の証明も再検査する。

~~~sh
set -e
d=$(mktemp -d)
c++ -std=c++20 -O3 -Wall -Wextra -Werror -pedantic check_rank_three_tables.cpp check_rank_three_contacts.cpp -o "$d/three"
"$d/three" "$d/three.rows"
for name in two_theta theta_products cactus_bridge_chain rank_four_tables
do
    c++ -std=c++20 -O3 -Wall -Wextra -Werror -pedantic "check_$name.cpp" -o "$d/$name"
done
"$d/two_theta" "$d/pair.rows"
"$d/theta_products" "$d/products.rows"
"$d/cactus_bridge_chain" "$d/chain.rows" < "$d/three.rows"
for name in theta_contacts mandatory_entry optional_entry split_pair mixed_leaf cycle_pair leaf_parents leaf_twins paired_contacts contact_sets peel_contact wide_contacts three_contacts tricyclic_contact
do
    c++ -std=c++20 -O3 -Wall -Wextra -Werror -pedantic -DCHECK_RANK_FOUR_ROWS "check_$name.cpp" -o "$d/$name"
    case "$name" in
        mandatory_entry) set -- "$d/three.rows" "$d/pair.rows" "$d/patch" ;;
        paired_contacts|contact_sets|peel_contact|wide_contacts|three_contacts|tricyclic_contact) set -- ;;
        *) set -- "$d/three.rows" "$d/pair.rows" ;;
    esac
    "$d/$name" "$@" 2>"$d/$name.rows"
done
"$d/rank_four_tables" "$d" "$d/four.rows"
python3.12 -B check_rank_four_tables_small.py "$d/four.rows"
~~~

末尾二本の期待値は次の通り。

~~~text
distinct 54745 retained 19916 optional 10392 mandatory 9524
graphs [(0, 24), (1, 54), (2, 92), (3, 134), (4, 154)]
roots [(0, 141), (1, 345), (2, 612), (3, 905), (4, 1054)] fields 122280
~~~

[独立な有限検査](check_rank_four_tables_small.py)は二〜七点で階数四までの全連結盤を同型を除いて生成し、各根について駒配置から直接四十欄を計算する。その盤とビットが同じで全欄が下界になる一つの表があるかを検査した。この有限検査だけで全域の結論を出してはいない。

[Beeler–Rodriguez §5 (i),(ii)](https://msp.org/involve/2012/5-4/involve-v5-n4-p08-p.pdf#page=8)の一穴と辺削除、[REGS 2013](https://dwest.web.illinois.edu/regs/foolsol.html)の半分予想に関連する派生問題である。[先行研究の記録](PriorSolitaire.md)と fool’s solitaire、cyclomatic rank、cactus、bicyclic graph、rooted graph による検索で同じ表を確認していない。新規性は未確認。AI による研究と検算であり、人による査読と Lean 形式化は未了。次は橋でつなぐ二つの盤がともに階数四のときに、どこまでこの族だけで済むかが問題になる。
