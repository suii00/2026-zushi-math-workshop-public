# 問題02　Gale’s Nim の判定に必要な状態数

昇順に並べた正の四山を二進表示し、四つのビットを下位桁から同時に読む。最上位列には少なくとも一つの 1 がある。各手は一山だけを減らし、非空の山が一つ以下になれば終局とする。公開短報p.2の定理2は、この入力規約で必敗局面を正しく判定する決定性有限オートマトンに「少なくとも 1,048,576 状態が必要である」と述べる。今回 Open Math OS の Lean カーネルで証明できた状態数は **23以上**。公表値を上回る候補 **1,535,997** については、原典と同じ入力語で1,535,997個の接頭辞を構成し、各接尾辞で完成した語が正規になる条件も証明した。ゲームの勝敗による識別を別実装で数値検算した。[公開短報の定理2、pp. 2–3](https://zushi-math-workshop.hora-algebra.chatgpt.site/notes/gale-finite-machines.pdf#page=2)・[問題ページ](https://zushi-math-workshop.hora-algebra.chatgpt.site/problems/gales-nim/)

| 実行場所 | 検証した対象 | 証拠 |
|---|---|---|
| Open Math OS、Linux、Lean 4.35.0、Mathlib | 23本の接頭辞について、全253組に共通接尾辞を与え、完成した二局面が正規入力で勝敗が異なることを証明した。正答する有限オートマトン全体への下界となる。 | [公開用ZIP](gale-round3-final.zip)・[原本の検証](archive-verification.log) |
| ローカル、macOS、Lean 4.35.0、Std | 長さ1〜5の全接頭辞の識別子と、長さ6の選出した識別子を合わせた名簿は重複なし、長さは1,535,997。長さ6の第1成分はすべて16未満。 | [名簿の定義](PrefixMask.lean)・[証明の生成とビルド](check_representatives.py)・[公理を含むビルド記録](prefix-build.log) |
| ローカル、Python | OSのZIPに収めた23本と独自に求めた23本を、一山を減らす合法手から再計算した勝敗表で照合。各証書の253組について、完成語506件の正規性と勝敗の不一致を検査した。 | [証書](box17-witnesses.json)・[検証器](check_box17.py)・[実行結果](box17-check.log) |
| ローカル、C++17 | 1,535,997に必要な勝敗署名を完全比較した。すべての識別に狭義昇順かつ最小山3以上・最大山1023以下の局面を選べることも検算した。 | [第1実装の結果](residuals.log)・[狭い条件での検算結果](domain.log)・[計数の導出](../../research-round-1/02-audit/results.md) |

## Open Math OS の23状態

公式カタログで `lean-workflow` の `SKILL.md` を確認し、既存プロジェクトの問題02監査チャットで `/skill lean-workflow` を指定した。前巡は各山11以下の箱で5状態を認証した。今回は各山17以下の**座標順を区別する104,976局面**（ゼロを含む $18^4$）の勝敗表を検証した。これを使って16状態を認証し、さらに同じ箱から見つけた23本に対して次の定理が通った。[公式スキルカタログ](https://skills.openmathmodel.org/index.json)・[前巡の5状態ビルド](../../research-round-2/nim-van-eck/os-verification/kernel-build.log)

```lean
Gale.twentythree_states {M : DFA Column} [Fintype M.State]
  (hM : Correct M) : 23 ≤ Fintype.card M.State
```

`#print axioms` の出力は `[propext, Classical.choice, Quot.sound]`。接頭辞の後に同じ語を追加して一方が必敗、他方が必勝になるなら、その時点で二つの状態は異なる。正の広義昇順で最大17の局面に限ると4,845組あり、すべての位置で語を切ると9,561個の接頭辞が現れる。OSは、共通接尾辞による勝敗の食い違いを辺として23頂点のクリークを得た。従って任意の正規入力に正答する機械には少なくとも23状態が必要になる。ローカル検算はゼロを含む**整列済み5,985局面**を直接評価し、独自の23本を検証した。[勝敗と判定機械の定義](../../research-round-1/02-audit/open-math-os/GaleLowerBound.lean)・[23本の検証器](check_box17.py)

### 公開用ZIPと原本の記録

[公開用ZIP](gale-round3-final.zip) は181ファイル、3,648,027バイト。SHA-256 は `df338c771e16b467bf29c35e248ef79860c17f21f0b31e57b3da4d9e7594aff7`。証明の入口は、展開先の `lean/problem02-gale-lower-bound/round3/` にある `REPORT.md` と `twentythree/GaleTwentyThree.lean`。Lean のソース、証書、検算結果は原本と同じで、`ZIP-MANIFEST.sha256` は目録自身を除く180件を照合する。

[原典PDF](https://zushi-math-workshop.hora-algebra.chatgpt.site/notes/gale-finite-machines.pdf)と[公開検算器](https://zushi-math-workshop.hora-algebra.chatgpt.site/notes/verify_gale_residuals.cpp)は出典サイトから入手できる。これら2点、公開検算器から派生した補助コード2件、専用スクリプト1件は公開用ZIPから除いた。原典のハッシュは ZIP 内の `round3/source/SHA256SUMS` にある。以下の手順では、保存した代表列を独立実装で検査できる。

[取得時の検証ログ](archive-verification.log)と[当時の検証画面](open-math-os.jpg)は Open Math OS の原本の記録。原本は185ファイル、3,801,590バイト、SHA-256 は `8f836a2c27fb7a459d997069e120e8ec3cdcd177c820924bcf11157d858f014c`。原本の目録では自己参照の1行だけが不一致で、残る184件はすべて一致した。

原本のZIPを使い、macOS（arm64）でも23状態の最終定理まで再ビルドした。公式Mathlib v4.35.0（コミット `56a005855ea17e0b0958f73ec801ae140b0a1679`）を用意し、ゲーム定義、勝敗表の18分割、23本の識別を含む28モジュールを空のビルド先で順にコンパイルした。終了コードは0で、最終定理の型と依存公理はOSの出力と一致した。[再ビルド用スクリプト](rebuild_archive.py)・[Macでの全ビルドログ](archive-lean-build.log)

## 1,535,997個の代表と残る証明

$w$ 列の接頭辞を低位部 $r$、$t$ 列の共通接尾辞を高位部 $q$ と書くと、完成した局面の第 $i$ 成分は $r_i+2^w q_i$ である。$Q_t$ は正の狭義昇順の四組 $q_1<q_2<q_3<q_4<2^t$ のうち、$q_4$ のビット長が $t$ のもの。各接頭辞に対して $Q_t$ のうち必敗になる接尾辞を集めたものが勝敗署名である。同じ $Q_t$ 上で署名が異なることが状態を区別する根拠になる。[接尾辞と識別手順](../../research-round-1/02-audit/results.md#区別に使う接尾辞)

- **ローカルの選出。** 幅1〜5の接頭辞は合計1,118,480個あり、計算上すべて $Q_5$ で識別できる。幅6で $r_1<16$ の4,194,304個について $Q_4$ 署名を比べ、幅1〜5に現れない417,517種類を得た。各種類から先頭の識別子を一つ選び、所属をビット列に記録した。[選出コード](../../research-round-1/02-audit/verify_domain.cpp)・[圧縮したビット列](six-prefix-mask.bin.gz)
- **OSの独立検算。** XORの公式を使わず整列局面の勝敗を計算した。幅6を全探索した $Q_4$ 署名は1,725,734種類。そのうち125,742種類は幅1〜5にも現れ、差し引き1,599,992種類を追加できる。OSはこれらの代表をOSの識別子順に並べて先頭417,517個を採用し、候補値を再現した。両経路では代表の選び方が違う。全追加分を採った2,718,472も数値検算の段階にある。[OSの計算記録を含む公開用ZIP](gale-round3-final.zip)
- **同じ名簿での照合。** 幅6の四成分を同じ順序に直すと、ローカル・OSの代表各417,517個のうち、実際の接頭辞が一致するのは80,574個だった。ローカルでOSのno-XOR実装を再ビルドし、最大山1023の必敗集合を再生成した。613,876,156バイトのチェックポイントのSHA-256はOSと一致。ローカルの名簿そのものをこの表にかけると、幅6同士の重複も旧群との衝突も0件だった。[交差検証コード](crosscheck_representatives.py)・[実行ログ](crosscheck.log)
- **Leanで証明した名簿。** ローカルのビット列は展開すると524,288バイト、SHA-256 `e628bc666725bd84262d6670f162bd791291233e33940bc7e0243d98536f8f34` になる。8モジュールで全ビットを検証し、`GaleWitness.explicit_prefix_inventory` で幅付き識別子の `Nodup` と長さ、`GaleWitness.first_six_digit_component` で幅6の第1成分の上限を証明した。両定理の依存公理は標準の3個だった。[ビルドログ](prefix-build.log)

ローカルのMathlibで、ZIPから取り出した無変更のゲーム・入力定義に、この名簿を接続した。 `actual_word_inventory` は実際の四山の接頭辞1,535,997個がすべて異なることを証明する。 `actual_completion` は、正で狭義昇順、最上位桁が非零、合計10桁以下という条件を満たす任意の共通接尾辞について、完成語が正規で最大山1023以下になることを証明する。 `state_bound_of_game_witnesses` は、名簿中の各二語についてそのような接尾辞で実ゲームの勝敗が異なるという仮定を置けば、状態数が1,535,997以上となることを示す。この勝敗差は独立計算で確認し、Leanによる証明が残る。[具体的な3定理](encoding/ActualWords.lean)・[依存公理とビルドログ](encoding/build.log)・[再現手順](encoding/README.md)

ローカルでは、三山を固定したときに必敗となる第4山を求める補題も形式化した。たとえば最初の二山がともに正なら、先の三山のいずれかを減らして必敗へ移れる高さを除き、残る最小の高さが唯一の必敗補完となる。任意の有限箱で三山ごとの疎な表を合法手の勝敗に接続する補題を証明し、元のゲーム定義を直接インポートして、最大山7の512行・4,096局面でも証書を検査した。[補完定理とビルド](completion/README.md)

**次の一手。** OSではすでに山の並べ替えで勝敗が保存されることと、最大山3までの61要素の疎な必敗集合の完全性・健全性を証明している。これを使い、最大山1023までの必敗四組の疎な証書について、各ラベルが実際の合法手の再帰に従うことをLeanで検証する。次にこのラベルと $Q_4,Q_5$ の署名を接続し、同じ幅・異なる幅の各代表対について、二つの正規入力の勝敗を分ける共通接尾辞の存在を証明する。最小山3以上という強い条件には、幅1の例外8本で $q_1\ge2$ に制限した検査も必要になる。この接続が成立した時点で、名簿の個数を一般の状態数下界補題に渡せる。[一般補題](../../research-round-1/02-audit/open-math-os/GaleLowerBound.lean)・[8本の検算ログ](domain.log)

## ローカルで再現する

リポジトリのルートから Python 3 の標準ライブラリだけで、公開用ZIPの整合性と小さい箱の証人を検査できる。

```sh
python3 -B research-round-3/gale/rebuild_archive.py --audit-only
python3 -B research-round-3/gale/check_box17.py
```

以下は Python 3 の標準ライブラリ、C++17、Lean 4.35.0を使用する。交差検証は約614 MBの作業用ファイルを一時ディレクトリに置く。最後のPythonコマンドは `PATH` 上の `lean` を使い、一時ディレクトリでカーネル検査を行う。

```sh
work=$(mktemp -d)
clang++ -O3 -std=c++17 research-round-1/01-03/gale.cpp -o "$work/residuals"
"$work/residuals"
clang++ -O3 -std=c++17 research-round-1/02-audit/verify_domain.cpp -o "$work/domain"
"$work/domain" --representatives "$work/representatives.bin"
gzip -dc research-round-3/gale/six-prefix-mask.bin.gz > "$work/archived.bin"
cmp "$work/representatives.bin" "$work/archived.bin"
python3 -B research-round-3/gale/crosscheck_representatives.py
python3 -B research-round-3/gale/check_representatives.py
```

Mathlib v4.35.0のビルド済みプロジェクトから、次のコマンドでZIPの23状態定理を再現できる（`WORKSHOP` はこのリポジトリの絶対パス）。

```sh
lake env python3 "$WORKSHOP/research-round-3/gale/rebuild_archive.py"
```
