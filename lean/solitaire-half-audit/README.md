# 問題13　原問の半分下界を公開 Lean 証明から再検証した

2026年12月28日。**二頂点以上の有限単純連結グラフでは、最初の穴を一つ選んで、独立数の半分以上の駒を残せる。** [ずしフェス問題13](https://zushi-math-workshop.hora-algebra.chatgpt.site/problems/fools-solitaire/)と [REGS 2013 Problem 2](https://dwest.web.illinois.edu/regs/foolsol.html) のこの範囲は肯定的に解決している。一頂点を含めると、その盤だけが反例になる。唯一の頂点を空けるため $F=0$、$\alpha=1$ である。

証明は **@avigshragai** が公開した [A paired inequality for Fool’s Solitaire v1.0.0](https://github.com/avigshragai/fools-solitaire-lean/blob/944a5b489ec923bffc78b57ec8b39298c44d12b5/README.md) による。[固定コミット](https://github.com/avigshragai/fools-solitaire-lean/commit/944a5b489ec923bffc78b57ec8b39298c44d12b5) の証明ソースを変更せずに再ビルドした。ここで加えたのは検証と定義の照合である。公開元は証明の作成と Lean による形式化に AI を用いたと明記している。今回の追試も AI による。人間の専門家による査読や発見の先後は判定していない。

[検証ログ](verification.txt) ／ [駒による定式化](PegBridge.lean) ／ [公理とカーネルの検査](verify.py) ／ [小さい盤の別計算](check_small.py)

## 1　何を証明しているか

$F$ は動けなくなったときの駒数を、初期穴と合法手順の両方について最大にした値。$\alpha$ は互いに隣り合わない頂点集合の最大の大きさである。公開版の [solitaire_witness](https://github.com/avigshragai/fools-solitaire-lean/blob/944a5b489ec923bffc78b57ec8b39298c44d12b5/LeanPractice/FoolsSolitaire/Results/Witnesses.lean#L30-L38) を用いると、最大値を定義する関数を原問の解釈に使わずに済む。

> 初期穴を一つ選び、そこから合法手だけで一つの終局に至る。その終局の駒数の二倍は、どの独立集合の大きさ以上にもなる。

最大独立集合をこの「どの独立集合」に代入すると $2F\ge\alpha$ が従う。独立集合ごとに違う初期穴や終局を選ぶ必要はない。公開版には直接 $F\ge\lceil\alpha/2\rceil$ と書いた[定理](https://github.com/avigshragai/fools-solitaire-lean/blob/944a5b489ec923bffc78b57ec8b39298c44d12b5/LeanPractice/FoolsSolitaire/Results/Disconnected.lean)もある。

| 確認した条件 | 公開版の [Core/Model.lean](https://github.com/avigshragai/fools-solitaire-lean/blob/944a5b489ec923bffc78b57ec8b39298c44d12b5/LeanPractice/FoolsSolitaire/Core/Model.lean) と今回の照合 |
| --- | --- |
| 盤 | 単純無向グラフ上の有限集合。今回は有限型の全頂点を使い、外部の点はない |
| 一穴 | 公開版では穴集合が単集合。駒で表すと全頂点から一つ除いた集合 |
| 一手 | 駒のある異なる二点 p、q と空いた r を使う。辺 pq、qr があればよく pr があってもよい。p、q の駒を消し r に一駒を置く |
| 到達 | 公開版の `Reach` は零手と合法手の追加で生成される。駒で書いた規則の反射推移閉包に移した |
| 終局 | そこから打てる手が一つもない。途中で打ち切れない。初めから手がなければ零手でよい |
| 独立集合 | 集合内のどの二頂点にも辺がない。最終盤面とは別に任意の集合を量化 |
| 連結性 | 一穴の結論は連結性を仮定せずに成り立つ。非連結盤では、穴のない別の成分に隣接駒が残ることを許している |

[原論文の定義](https://msp.org/involve/2012/5-4/involve-v5-n4-p08-p.pdf#page=3)と[星の中心を空けた場合の命題3.2](https://msp.org/involve/2012/5-4/involve-v5-n4-p08-p.pdf#page=5)も照合した。穴のある連結盤なら、隣接する駒があればその占有成分の境界から穴へ跳べる。従って終局の駒は独立である。[公開版の該当箇所](https://github.com/avigshragai/fools-solitaire-lean/blob/944a5b489ec923bffc78b57ec8b39298c44d12b5/LeanPractice/FoolsSolitaire/Core/Terminal.lean)もこの仮定を使う。

**独立に記述した規則との対応。** [PegBridge.lean](PegBridge.lean) では、穴集合を使わない一手 `Move` を定義した。`move_iff_step` は駒を動かす手と穴を動かす手が双方向に対応することを示す。一方で全手順を移し、逆の向きで終局に新しい手が生まれないことを示した。`half_bound` の結論には公開版の得点、独立数、終局、到達の定義は現れない。これで公開版の定義を取り違えた可能性を点検した。一般下界の証明自体には公開定理を使っている。

## 2　証明が閉じる仕組み

[中心の定理 paired_scores](https://github.com/avigshragai/fools-solitaire-lean/blob/944a5b489ec923bffc78b57ec8b39298c44d12b5/LeanPractice/FoolsSolitaire/Results/Main.lean) は、連結で二頂点以上の盤の異なる二点 $x,y$ について、次を与える。$f_x$ は穴を $x$ に固定した最大終局駒数、$f_{xy}$ は **最初から二点とも空けた** ときの値である。

$$
 f_x+f_{xy}\ge\alpha.
$$

三頂点以上の場合は、辺 $xy$ を一つ選ぶ。連結なのでこの二点の外に隣点 $z$ がある。$z$ を初期穴とし、$xy$ のうち $z$ に隣接する方を飛び越えれば、穴はちょうど $x,y$ になる。どの二穴手順もこの一手の後に続けられるので $f_{xy}\le F$。また $f_x\le F$ だから結論が出る。二頂点の連結盤は一駒で終わる。[一穴への導出](https://github.com/avigshragai/fools-solitaire-lean/blob/944a5b489ec923bffc78b57ec8b39298c44d12b5/LeanPractice/FoolsSolitaire/Results/FromPaired.lean)で両方を確認した。

難所は和の不等式である。[同時に示す五つの命題](https://github.com/avigshragai/fools-solitaire-lean/blob/944a5b489ec923bffc78b57ec8b39298c44d12b5/LeanPractice/FoolsSolitaire/Induction/Contracts.lean)を [頂点数について強い帰納法](https://github.com/avigshragai/fools-solitaire-lean/blob/944a5b489ec923bffc78b57ec8b39298c44d12b5/LeanPractice/FoolsSolitaire/Induction/Assemble.lean)で証明する。帰納法で呼べる盤は現在より真に小さい。同じ大きさでは指定一穴と二穴・三穴の組を先に処理し、指定一穴から葉、葉から枝、指定一穴から対の評価を得る。最後の[場合分け](https://github.com/avigshragai/fools-solitaire-lean/blob/944a5b489ec923bffc78b57ec8b39298c44d12b5/LeanPractice/FoolsSolitaire/Paired/Step.lean)は閉路、葉、橋を扱う。必要な五つの証明を `all_producers` が渡すため、最終定理に未解決の補題を仮定として残していない。

**初期穴の指定との違い。** [固定穴の評価](PegBridge.lean)も同じ帰納法の `PrescribedBound` から取り出して検証した。二頂点以上の連結盤の任意の指定穴で $f_x\ge\lfloor\alpha/2\rfloor$。切り上げまで要求すると、辺 01、02、03、34 の木で破れる。独立数は 3 で、穴 3 では高々一駒、穴 4 なら三駒を残せる。四角形ではどの穴でも一駒、独立数は 2 で、原問の係数は鋭い。

## 3　実行した検査

| 検査 | 結果 |
| --- | --- |
| 版の照合 | 公開タグ v1.0.0 のコミットと配布アーカイブが一致。`SHA256SUMS` の全140項目はビルド前後とも一致 |
| ビルド | Apple Silicon、Lean と Mathlib は v4.38.0-rc2。証明本体136モジュールと集約用1モジュールをソースから通常ビルドして成功 |
| 厳しい警告設定 | 別実行の `lake --fail-level=warning build LeanPractice` は警告7件により終了コード1。内容は下記 |
| 最終検査 | `Final.lean` を通常と `-t0 -DwarningAsError=true` で実行。両方とも終了コード0、公開元の [Final.txt](https://github.com/avigshragai/fools-solitaire-lean/blob/944a5b489ec923bffc78b57ec8b39298c44d12b5/verification/Final.txt) とバイト単位で一致 |
| 公理 | 公開12宣言と追加の2宣言で、それぞれ `propext`、`Classical.choice`、`Quot.sound` のみ。未証明の穴を表す `sorryAx` や独自の公理への依存なし |
| カーネルによる再検査 | 公開12宣言を根として依存先を含む証明を `leanexport` で書き出し、空の環境で再生。追加の2宣言でも同じ検査を実施。いずれも同梱の `leanchecker` と `leanchecker-paranoid` の両方が受理 |
| 意図的な誤り | 一時コピー内の `PegBridge.half_bound` の証明項を命題そのものに取り替えた。通常のチェッカーが対象宣言を名指しして型の不一致で拒否 |
| 別計算 | 二〜六頂点のラベル付き単純グラフ全33,866通りで一穴の下界が成立。連結27,475通りの異なる二点の順序付きの選び方816,162通りで和の不等式が成立 |

公開ソースの警告は、モジュール説明の位置が4件、ヘッダーが短いとの指摘が1件、`alpha_parts` の型で不要な等号判定が1件、`nested_step` で明示的に使わないサイズ仮定が1件だった。証明を変更したり警告を消したりせず、通常設定での再ビルドには別の空のビルド先を使用した。追加検証用の Lean ファイルは警告をエラーとしても通る。

**検証範囲。** Mathlib 側は必要な依存の配布キャッシュを使用した。公開定理から到達する証明とその依存を [Lean 4.38 の再生処理](https://github.com/leanprover/lean4/blob/f0762daa887268d43a6198ba4c4eed7f8e3ad59b/src/lean/LeanChecker.lean)で検査した。Mathlib の無関係な全宣言の再ビルドや、Lean 自身の健全性の証明はしていない。付属の二つの検査プログラムを独立した二種類の証明系とは数えない。小さい盤の別計算はルールの確認用で、一般証明は Lean の方である。

## 4　追試

実行環境は macOS arm64、Git、elan、Python 3.12.16。リポジトリ直下で次を実行する。新規の一時ディレクトリに固定版を用意する。外部ソースやビルド生成物をこのリポジトリには収録していない。

~~~sh
set -eu
audit="$PWD/lean/solitaire-half-audit"
work="$(mktemp -d)"
git clone --depth 1 --branch v1.0.0 https://github.com/avigshragai/fools-solitaire-lean.git "$work/proof"
cd "$work/proof"
test "$(git rev-parse HEAD)" = 944a5b489ec923bffc78b57ec8b39298c44d12b5
shasum -a 256 -c SHA256SUMS
elan toolchain install leanprover/lean4:v4.38.0-rc2
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
lake exe cache get Mathlib.Algebra.BigOperators.Group.Finset.Basic \
  Mathlib.Combinatorics.SimpleGraph.Basic Mathlib.Data.Finset.Card \
  Mathlib.Data.Finset.Lattice.Fold Mathlib.Data.Finset.Max \
  Mathlib.Data.Finset.Powerset Mathlib.Data.Finset.Range Mathlib.Data.Finset.Union
lake build LeanPractice
python3.12 -B "$audit/verify.py" "$work/proof"
python3.12 -B "$audit/check_small.py"
~~~

指定版の Lean のコミットは `f0762daa887268d43a6198ba4c4eed7f8e3ad59b`、Mathlib は `3b556f815b813d7d43e156c4ffc2c07abb413ce0`。公開版に Lake のマニフェストが含まれないため、再解決された依存のコミットも[ログ](verification.txt)に記録した。手元では同じ固定コミットの ZIP を用いた。追試ではタグから取得して照合できる。

[verify.py](verify.py) は検査対象の名前がエクスポートに実在することと、公理宣言名の集合も照合する。出力のうち定理のレコード数には依存先も入る。[check_small.py](check_small.py) は全ての駒集合を駒数の少ない順で処理し、合法手がなければ現在の駒数、あれば各遷移先の最良値の最大を採る。独立数は全頂点部分集合から直接求める。

## 5　研究記録への影響

原問について、グラフの種類やマッチング数を限った既存の半分下界はこの一般結論に含まれる。本リポジトリの別証明や、特定の盤でのより強い評価は区別して読む。辺を消すときの増減は [REGS Question 3](https://dwest.web.illinois.edu/regs/foolsol.html) に属し、原問とは結論が異なる。次に確かめる価値があるのは、同時帰納法のどの補題を簡潔な手証明に置き換えられるかである。
