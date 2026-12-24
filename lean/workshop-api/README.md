# 問題10の形式化と軌道証書の交換

問題10のGPF-Tribonacciでは、どの素数三つ組から始めても、ある時点以降のすべての項が奇素数になる。この事実をLean 4.36.0で証明した。これにより、元の最終周期性予想は奇素数三つ組だけについて示せばよい。任意の奇素数三つ組から始まる軌道の有界性と最終周期性は未解決である。奇素数への還元の文献上の新規性は確認中。[形式証明](../problem10-gpf-tribonacci/Parity.lean)・[数学的な証明と文献照合](../../research-round-11/gpf-tribonacci/parity.md)・[Back–Caragiu §3](https://www.fq.math.ca/Papers1/48-4/Back_Caragiu.pdf#page=3)・[Horaの公開短報](https://hexagonmath.org/2611.00579v1)

証明では、2が残る三つ組のうち二つの型の再帰を一変数の写像 $p\mapsto\operatorname{gpf}(p+4)$ に帰着する。この写像は奇素数から始めると $3\to7\to11\to5\to3$ に入り、この周期の隣接対から2を再生成できない。数学的な証明では、初期最大値 $M$ から奇素数だけになるまでの遷移回数が $O(\log M)$ であることも示した。各成分が1,000以下で2を含む84,169個の順序付き三つ組を独立の篩で調べると最長11回だった。$(22907,109073,2)$ は13回で初めて奇素数だけになる。[一変数のLean証明](../problem10-gpf-tribonacci/UnaryFour.lean)・[証明](../../research-round-11/gpf-tribonacci/parity.md)・[独立の篩](../../research-round-11/gpf-tribonacci/check_parity.py)

Leanでは最大素因数の仕様から漸化式を構成し、各軌道が最終周期的であることと有界であることの同値を証明した。また、局所的な三つ組の最大値を次項が超えるのは、三つ組の和が素数であるか、三つ組が $(2,2,2)$ であるときに限る。[定義・定理・証書検査](../problem10-gpf-tribonacci/GPFTribonacci.lean)・[決定的遷移の共通定理](FiniteOrbit.lean)

## Fable 5.2の査読と追加結果

Fableは2が消える証明を点検し、二つの2が続く場合と一つおきに2が出る場合の間の遷移を明示するよう指摘した。また、奇素数 $p>3$ から一変数の写像を高々2回反復すると $p$ 未満になると指摘した。両方をLeanで確認した。[奇素数への還元](../problem10-gpf-tribonacci/Parity.lean)・[2回以内の下降と半減](../problem10-gpf-tribonacci/UnaryFour.lean)

Fableが提案した素数和の連続回数を検算し、上限を**6回**と証明した。6回を達成するのは $(5,3,3)$ だけで、次の6項は $11,17,31,59,107,197$、その次の和は合成数 $363$。3を超える素数だけで始める場合の上限3回は公開短報にあり、今回のLeanにも含めた。[Leanの定理と証人](../problem10-gpf-tribonacci/PrimeSumRuns.lean)・[合同式による証明](../../research-round-11/gpf-tribonacci/prime-sum-runs.md)・[Horaの備考4.2](https://hexagonmath.org/pdf/2611.00579v1#page=8)

## PythonとLeanの相互利用

PythonのHTTP APIとLeanのコマンドが同じJSONをそれぞれ生成し、相手の出力を自分の実装で検算する。問題10では三つ組が状態全体なので、再来すると以降の周期が証明できる。問題12のVan Eck数列では添字17と35の三つ組がともに $(0,5,3)$ だが、次項はそれぞれ0と5である。同じAPIで履歴から有限列を検算でき、周期の証書は問題10に適用する。[Python API](orbits.py)・[Leanのコマンド](Exchange.lean)・[問題12の形式証明](VanEckWindow.lean)

`POST /v1/orbits/generate` は次の入力を受け付ける。`length` は初期値を含む項数で、上限は2,048。問題10のAPI実装では初期素数の上限を1,000,000とした。添字は0始まり。

```json
{"schema":"zushi-workshop.orbit/v1","problem":"10","seed":[2,3,5],"length":104}
```

応答には指定の `schema`、`problem`、`seed`、有限列 `terms`、周期証書 `cycle` が入る。`POST /v1/orbits/verify` はこの応答を受け取る。問題10の `cycle` は `{"start":1,"period":100}` のように再来する二つの三つ組の先頭添字の差を表す。生成側は観測した最初の再来を選び、検証側は提示された周期が正かつ二つの状態が等しいことを確認する。`cycle: null` はこの証書に周期の主張がないことを表す。問題12の `seed` は `[0]`、`cycle` は常に `null`。

リポジトリのルートから以下を実行すると、Leanの定理をビルドし、ローカルHTTP経由で4例の証書を双方向に照合する。有限列や周期を改変した8件が両側で拒否されることも調べる。ループバックへの待ち受けが制限される環境では `--cli-only` で同じJSONを検算できる。[再現コード](verify_exchange.py)

```sh
python3 -B lean/workshop-api/verify_exchange.py
```

APIを手元から呼び出す場合は `python3 -B lean/workshop-api/orbits.py serve --port 8080` で起動する。待ち受け先は `127.0.0.1`。

## Open Math OS Platform API

Platformキー（`nuc_oc_…`）は、失効させるまで、所属するすべてのチームで発行者の権限を使う。許可されているプロジェクトのファイル読み書きやチャットの作成にも使える。プロジェクト単位のModelキー（`nuc_ak_…`）はモデル推論用で、Platform APIのファイル交換には使えない。[公式仕様](https://os.openmathmodel.org/v1/doc#description/quick-start)・[Platform APIの認証](https://os.openmathmodel.org/v1/doc#description/how-the-api-works)

接続だけ試すときは、リポジトリのルートで次の二つを自分のターミナルから実行する。最初のコマンドは送信予定を表示するだけで、キー入力も通信も行わない。二つ目は同じ送信先を表示してからキーを非表示で受け取り、`https://os.openmathmodel.org/v1/orgs` に読み取りリクエストを1回送る。キーはそのHTTPSリクエストの認証に使い、ファイル、コマンド引数、環境変数への保存は不要。応答から表示するのはHTTPステータスだけ。HTTP 200はキーが受理されたことを示し、プロジェクトの権限は別途確認できる。操作範囲はコマンドの実装で決まり、キー自体の権限はOpen Math OSの設定に従う。[確認コマンド](open_math_os.py)・[認証の公式例](https://os.openmathmodel.org/v1/doc#description/platform-api)

```sh
python3 -B lean/workshop-api/open_math_os.py --check --dry-run
python3 -B lean/workshop-api/open_math_os.py --check
```

証書を往復するときは、送信先、チーム、プロジェクト、パス、ファイルのサイズとSHA-256を表示する。対話モードでは、その実行で使うパスを確認し、`upload` と入力してからキーを入力する。アップロード先は実行ごとに生成し、証書は往復後もプロジェクトに残る。実キーによる往復は未検証。[往復クライアント](open_math_os.py)・[ファイルAPIの公式仕様](https://os.openmathmodel.org/v1/doc#tag/Files/files_upload)

```sh
python3 -B lean/workshop-api/orbits.py generate > certificate.json <<'JSON'
{"schema":"zushi-workshop.orbit/v1","problem":"10","seed":[2,3,5],"length":104}
JSON
python3 -B lean/workshop-api/open_math_os.py --prompt-key "$OPENMATHOS_TEAM_ID" 2026-math-workshop certificate.json
```
