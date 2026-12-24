"""Build the Lean checkers and replay the JSON exchange in both directions."""

import argparse
import copy
import json
import os
import subprocess
from http.server import HTTPServer
from pathlib import Path
from tempfile import TemporaryDirectory
from threading import Thread
from urllib.error import HTTPError
from urllib.request import Request, urlopen

from orbits import OrbitHandler, SCHEMA, generate, verify


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PROBLEM_10 = ROOT / "lean/problem10-gpf-tribonacci"
LEAN = ["lean", "+leanprover/lean4:v4.36.0"]


def lean_command(*args, env, **kwargs):
    return subprocess.run(LEAN + list(map(str, args)), cwd=ROOT, env=env, **kwargs)


def build(env, directory):
    for source in (
        HERE / "FiniteOrbit.lean",
        PROBLEM_10 / "GPFTribonacci.lean",
        PROBLEM_10 / "UnaryFour.lean",
        PROBLEM_10 / "Parity.lean",
        PROBLEM_10 / "PrimeSumRuns.lean",
        ROOT / "research-round-4/games/VanEckReturn.lean",
        HERE / "VanEckWindow.lean",
    ):
        output = Path(directory) / f"{source.stem}.olean"
        lean_command("-o", output, source, env=env, check=True)


def lean_api(env, operation, payload, expected_exit=0):
    run = lean_command("--run", HERE / "Exchange.lean", operation,
                       env=env, input=json.dumps(payload), text=True, capture_output=True)
    if run.returncode != expected_exit:
        raise RuntimeError(f"Lean {operation} exited {run.returncode}\n{run.stdout}{run.stderr}")
    return json.loads(run.stdout)


def http_api(port, operation, payload, expected_status=200):
    request = Request(f"http://127.0.0.1:{port}/v1/orbits/{operation}",
                      data=json.dumps(payload).encode(), method="POST",
                      headers={"Content-Type": "application/json"})
    try:
        response = urlopen(request, timeout=10)
    except HTTPError as error:
        response = error
    with response:
        assert response.status == expected_status
        return json.load(response)


def replay(env, port):
    cases = [
        ("10", [2, 3, 5], 104, {"start": 1, "period": 100}),
        ("10", [22907, 109073, 2], 16, None),
        ("10", [5, 3, 3], 10, None),
        ("12", [0], 39, None),
    ]
    for problem, seed, length, cycle in cases:
        request = {"schema": SCHEMA, "problem": problem, "seed": seed, "length": length}
        python_result = (generate(request) if port is None
                         else http_api(port, "generate", request))
        lean_result = lean_api(env, "generate", request)
        assert python_result == lean_result
        assert lean_result["cycle"] == cycle
        expected = {"ok": True, "terms": length, "cycle": cycle is not None}
        assert lean_api(env, "verify", python_result) == expected
        python_check = (verify(lean_result) if port is None
                        else http_api(port, "verify", lean_result))
        assert python_check == expected
        terms = lean_result["terms"]
        if seed == [22907, 109073, 2]:
            assert next(i for i in range(length - 2) if all(
                p % 2 == 1 for p in terms[i:i + 3]
            )) == 13
        if seed == [5, 3, 3]:
            assert terms == [5, 3, 3, 11, 17, 31, 59, 107, 197, 11]
        if problem == "12":
            assert terms[17:21] == [0, 5, 3, 0]
            assert terms[35:39] == [0, 5, 3, 5]
        print(f"PASS both directions: problem {problem}, seed {seed}, length {length}, cycle {cycle}")

        wrong_term = copy.deepcopy(lean_result)
        wrong_term["terms"][-1] += 1
        wrong_cycle = {**lean_result, "cycle": {"start": 0, "period": 1}}
        for bad in (wrong_term, wrong_cycle):
            assert lean_api(env, "verify", bad, expected_exit=1)["ok"] is False
            if port is None:
                try:
                    verify(bad)
                except ValueError:
                    pass
                else:
                    raise AssertionError("Python accepted a forged certificate")
            else:
                assert http_api(port, "verify", bad, expected_status=400)["ok"] is False
    print(f"PASS both verifiers reject {2 * len(cases)} altered certificates")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cli-only", action="store_true", help="skip the HTTP loopback")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="zushi-lean-") as directory:
        env = {**os.environ, "LEAN_PATH": directory}
        build(env, directory)
        if args.cli_only:
            replay(env, None)
            return
        with HTTPServer(("127.0.0.1", 0), OrbitHandler) as server:
            thread = Thread(target=server.serve_forever, daemon=True)
            thread.start()
            try:
                replay(env, server.server_port)
            finally:
                server.shutdown()
                thread.join()


if __name__ == "__main__":
    main()
