# 第31巡の追試

2026年12月29日。[索引](README.md)の各稿に入力範囲、手順、期待値を掲載した。以下はリポジトリ直下からの実行例。Python 3.12.16、Apple clang 21 の C++20 と各 Lean プロジェクトの固定版で確認した。Python は標準ライブラリとリポジトリ内のコードを用いる。実行前に[検算時の注意](../SECURITY.md)も参照。アサーションを無効にしない。

## 1　最初に比較できるもの

|問い|原規則と比較する箇所|どこまでか|
|---|---|---|
|[二十八点](arms/Four.md)|[駒を追う](arms/check_four.py)・[穴から逆に読む](arms/check_holes.py)|枝のグラフを別に組み立て、価格と具体的な二手順を確認。全盤での最適性は手証明の上下界。|
|[五価格](arms/FivePrices.md)・[順序の項](arms/Quota.md)|[全盤](arms/check_prices.py)・[局所](arms/check_local.py)・[一枝との比較](arms/check_quota.py)|根付き七点までの入力生成を一部共有。二実装を完全独立とは数えない。|
|[二流入](exchange/Checks.md)|[全順序と全カット](exchange/check_entries.cpp)・[共用枠](exchange/check_shared.py)|前者は補給なし。後者は指定した順も含め 50,160 件。一般証明は両方に依存しない。|
|[中継点](cycles/Branches.md)・[反例の輪](cycles/Floyd.md)|[十三・二十二点](cycles/check_three.py)・[局所遷移](cycles/check_physical.py)・[別の最短路](cycles/check_floyd.cpp)|物理的な盤での局所一致 5,149 項。最短路の計算方法を変えても境界を切る補題は共通。|
|[マッチング不足数](matching/CheckDeficiency.md)|[木と追加辺](matching/check_deficiency.cpp)・[穴集合](matching/check_deficiency_holes.cpp)|指定一穴と隣接二穴は十六点、非隣接は十四点、任意の非空真部分集合の穴は七点まで。|
|[等号分類](extreme/CriticalTests.md)・[照合範囲](extreme/Audit.md)|[有限表](extreme/check_critical.cpp)・[再計算](extreme/check_audit.py)|任意の深さへの帰納には有限表が必要。照合は一部の規則を共有。|
|[周期とエントロピー](nim/CheckLattice.md)|[一周期](nim/check_rotation.py)・[小さい商](nim/check_lattice.py)・[逆構成](nim/check_realize.py)|有限トーラスでの一致を、無限グラフの全記録との一致に読み替えない。|

~~~sh
python3.12 -B research-round-31/arms/check_four.py
python3.12 -B research-round-31/arms/check_holes.py
python3.12 -B research-round-31/exchange/entries.py
python3.12 -B research-round-31/arms/check_quota.py
~~~

二十八点の $a=12$ を達成する列の $h$ は十三、$m=11$ を達成する別の列の価格は十五。共用枠の例は許可点なしで不能、各一点を許せば可能。一枝の比較の最終行は以下の通り。

~~~text
equal 99724 strict 0 full 274
~~~

## 2　検算器の一括追試

対象はこの巡の Python 41 本と C++ 9 本。新しい一時ディレクトリに実行ファイルを作る。Python のうち [接点](cycles/check_portal.py)と[等号の照合](extreme/check_audit.py)は C++ のソースから一時的な検査用プログラムを構成してコンパイルする。各実行が正常終了することと、出力が各稿の記載に対応することを調べる。

~~~sh
set -e
d=$(mktemp -d)
for f in research-round-31/*/*.py
do
  echo "$f"
  python3.12 -B "$f"
done
for f in research-round-31/*/*.cpp
do
  echo "$f"
  c++ -std=c++20 -O3 -Wall -Wextra -Werror -pedantic "$f" -o "$d/check"
  "$d/check"
done
~~~

## 3　Lean の対象

二つの既存プロジェクトの依存関係を準備済みの環境で使う。この巡の五ファイルは各プロジェクトの通常の一括ビルドとは別に読む。

~~~sh
set -e
(cd lean/edge-loss && lake env lean -DwarningAsError=true ../../research-round-31/arms/Gap.lean)
(cd lean/edge-loss && lake env lean -DwarningAsError=true ../../research-round-31/arms/Handle.lean)
(cd lean/edge-loss && lake env lean -DwarningAsError=true ../../research-round-31/matching/Deficiency.lean)
(cd lean/solitaire-gain && lake env lean -DwarningAsError=true ../../research-round-31/extreme/Transfer.lean)
(cd lean/solitaire-gain && lake env lean -DwarningAsError=true ../../research-round-31/exchange/Necessity.lean)
~~~

前の三本は Lean 4.37.0-rc1。順に[最大差の丸め](arms/Gap.md)四件、[道の漸化式](arms/Handle.md)五件、[マッチングからの係数計算など](matching/Deficiency.md)六件。後の二本は Lean 4.33.1。[移し替え](extreme/Lean.md)四件、[二流入判定の一部](exchange/Necessity.md)九件。合計二十八件の公理表示は propext、Classical.choice、Quot.sound のみ。五ファイルに未証明項なし。手証明で供給する仮定は各稿に明記した。
