# Gale’s Nim の状態数下界と、相異なる3以上の四山

**定理。** 正規の二進表示を下位桁から同期して読む一つの決定性有限オートマトンが、$3\le a<b<c<d<1024$ の全局面で Gale’s Nim の勝敗を正答するなら、少なくとも **1,535,997状態**を要する。山を一つ減らせ、非空の山が一つ以下になると終了する。入力一文字は四つのビットであり、最後の一文字は全ゼロ以外とする。対象は Nowakowski が未解決と記した範囲の有限部分である。[原典 A8、p.63](https://library.slmath.org/books/Book71/files/GONC6-04.pdf#page=9)

公開短報の定理2は整列した正の四山に **1,048,576状態**の下界を与える。その証明に出てくる最小の山も32以上なので、同じ公表下界は今回の約束でも成立する。初回研究は同じ1024未満の表を使い、長さの異なる接頭辞を区別して下界を487,421状態引き上げた。この監査ではその計算を再現し、新しい下界の全体が上記の約束でも成立することを以下の8件の検査で確かめた。従って制御状態をビットだけで表せば21ビット以上を要する。[公開短報、pp.2–3](https://zushi-math-workshop.hora-algebra.chatgpt.site/notes/gale-finite-machines.pdf#page=2)・[初回の証明](../01-03/results.md)

## 区別に使う接尾辞

$w$ 桁の低位接頭辞 $r$ と $t$ 桁の高位接尾辞 $q$ をつなぐと山は $x_i=2^w q_i+r_i$ となる。$Q_t$ は $1\le q_1<q_2<q_3<q_4<2^t$、$q_4\ge2^{t-1}$ を満たす四組。どの接頭辞でも山は狭義昇順となり、入力は正規となる。署名は $q\in Q_t$ のうち、連結した局面が必敗になるものの集合とする。同じ接尾辞を続けた出力が異なれば二つの接頭辞は別の状態に着く。

1. $w=1,\ldots,5$ の全接頭辞は $Q_5$ 上で相異なる1,118,480個の署名をもつ。$Q_4$ 上に移すと558,671種類になる。
2. $w=6$、$r_1<16$ の4,194,304接頭辞の $Q_4$ 署名は482,090種類。そのうち417,517種類は先の558,671種類に含まれない。この各種類から一つずつ代表を取る。
3. 最小山が3未満になり得るのは $w=1,\ r_1=0,\ q_1=1$ の場合に限る。その接頭辞は8個。各々について $Q_5$ を $q_1\ge2$ に制限しても、その署名に一致する既存接頭辞は自身1個だけだった。同様に $Q_4$ を $q_1\ge2$ に制限すると、追加した417,517種類の中に一致は0個だった。この8個がかかわらない比較には最初の二段の接尾辞がそのまま使える。すべての比較で $w+t\le10$。

これで区別した総数は $1,118,480+417,517=1,535,997$。8件の検算を省いて8接頭辞を全て除くだけでも、1,535,989状態の下界を得る。公表済みの「5桁の全接頭辞は相異なる状態」という事実だけから6桁や他の長さの状態数を加算することはできない。例えば16文字アルファベットで直近5文字を記録するシフトレジスタは、全5文字入力を区別し、$16^5$ 状態で動作する。

## 再現

2026年11月26日、Apple clang 21.0.0、arm64、C++17、最適化 `-O3`、assert有効。リポジトリのルートから実行する。

```sh
audit_dir=$(mktemp -d)
clang++ -std=c++17 -O3 research-round-1/01-03/gale.cpp -o "$audit_dir/gale"
"$audit_dir/gale"
clang++ -std=c++17 -O3 research-round-1/02-audit/verify_domain.cpp -o "$audit_dir/promise"
"$audit_dir/promise"
```

元の検証器は正の三山178,956,800組を補完値の mex と既出三山の禁止表で相互に照合した。小さい3,060局面は合法手の直接再帰とも一致した。正の必敗四組は38,236,185、公開条件を満たす必敗四組は25,471,269。全体の再現に7.49秒、最大常駐量676,773,888バイト。

追加の[約束付き検証器](verify_domain.cpp)は補完値の mex で必敗四組を再構築する。高位桁の四組の辞書順を保つ符号化を使うので、署名の $q_1\ge2$ 部分はソートされた整数列の連続した末尾として完全比較できる。8件とも「既存1・追加0」が成立した。追加の実行は8.22秒、最大常駐量609,566,720バイト。

```text
positive_P=38236185 old_five=1118480 old_four=558671 sampled_four=482090 added=417517 strict_lower_bound=1535997
```

別途、[短報の公開C++](https://zushi-math-workshop.hora-algebra.chatgpt.site/notes/verify_gale_residuals.cpp)を引数 `1024 5` で実行し、公表値を全て再現した。第4山候補は6,977,558,087個、実行15.77秒。`16 2` で直接再帰との3,060件を照合した。[固定二山の公開Python](https://zushi-math-workshop.hora-algebra.chatgpt.site/notes/verify_gale_transfer.py)では207,360件の照合に成功した。これは固定二山の転送機械の検査である。

## 文献上の範囲

2026年11月26日、Nowakowski の A8、公開短報、公開コード、Meadows の要旨を確認し、`Gale’s Nim four heaps one remaining`、`Gale’s Nim automata least significant bits`、`Gale’s Nim 1,048,576`、`Gale Nim (4,3) Brouwer Guy`、日本語のゲーム名・状態数で追跡した。同じ終了規則・同じ入力規約でこれより強い既報は確認できなかった。Meadows–Conover の基数4判定は二山が空になると終了する規則である。Brouwer と Guy の部分解析の未公表部分は照合できていない。原問題の一般分類、有限オートマトンの存在性、最小状態数は未確定。[Nowakowski](https://library.slmath.org/books/Book71/files/GONC6-04.pdf#page=9)・[Meadows の要旨](https://www2.cms.math.ca/Events/winter21/abs/pdf/cgt-am.pdf)

## Open Math OSで検証した範囲

同じ監査チャットで公式スキル `lean-workflow` と `lean-statement-audit` を指定し、完了した9ファイルを保存した。公開短報の正の広義昇順・正規二進入力と、非空の山が一つ以下なら終了する勝敗を形式化している。[報告全文](open-math-os/README.md)

| 主張 | 確認できた内容 |
|---|---|
| 異なる幅の接頭辞 | 同じ接尾辞で勝敗が分かれる二つの接頭辞には、別々の状態が必要。ゲームの勝敗との対応には、連結後の入力の正規性と、区別できる接尾辞の存在が必要。[一般補題](open-math-os/GaleLowerBound.lean) |
| 3状態以上 | 二つの接尾辞に対する勝敗の組はPP・NN・NPの3種類。合法手による有限の勝敗計算をカーネルで検証した。`three_states` の公理は `propext, Classical.choice, Quot.sound` のみ。小例には等しい山も含まれる。[3状態の証明](open-math-os/GaleThree.lean) |
| 5状態以上 | 16接頭辞と5接尾辞の80通りを検査。5種類の勝敗パターンを得た。全20,736局面の証書はネイティブ実行で検証し、最終定理にその実行結果を信頼する追加公理が1個残った。全表をカーネルで検査する試行はメモリ不足で終了。[5状態の証明](open-math-os/GaleFive.lean)・[メモリ使用量の記録](open-math-os/kernel-decide-five-failed.log) |

証明のビルドはOpen Math OSのLinux・Lean 4.35.0・Mathlib環境で行われた。ローカルでは `python3 -B research-round-1/02-audit/open-math-os/verify_small.py` を再実行し、二つの証書と実行ログのPython出力の一致を確認した。正の広義昇順を対象とする小例と一般補題が検証できた段階である。冒頭の1,535,997状態を形式化するには、全接頭辞の正規性と区別の証明をその一般補題に接続する必要がある。[Linuxでのビルドログ](open-math-os/build.log)・[独立実装](open-math-os/verify_small.py)
