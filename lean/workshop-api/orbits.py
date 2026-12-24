#!/usr/bin/env python3
"""Exchange finite workshop-orbit certificates over stdin/stdout or local HTTP."""

import argparse
import json
import sys
from http.server import BaseHTTPRequestHandler, HTTPServer
from math import isqrt


SCHEMA = "zushi-workshop.orbit/v1"
MAX_TERMS = 2048
MAX_SEED = 1_000_000


def largest_prime_factor(n):
    factor = 2
    largest = 1
    while factor * factor <= n:
        while n % factor == 0:
            largest = factor
            n //= factor
        factor = 3 if factor == 2 else factor + 2
    return max(largest, n)


def natural(value):
    return type(value) is int and value >= 0


def header(payload):
    if not isinstance(payload, dict) or payload.get("schema") != SCHEMA:
        raise ValueError("unsupported orbit schema")
    problem = payload.get("problem")
    seed = payload.get("seed")
    if not isinstance(seed, list) or not all(map(natural, seed)):
        raise ValueError("seed must be an array of natural numbers")
    if problem == "10":
        if len(seed) != 3 or not all(
            2 <= p <= MAX_SEED
            and all(p % d for d in range(2, isqrt(p) + 1))
            for p in seed
        ):
            raise ValueError("problem 10 requires three primes up to 1000000")
    elif problem == "12":
        if seed != [0]:
            raise ValueError("problem 12 requires seed [0]")
    else:
        raise ValueError("unsupported problem")
    return problem, seed


def prefix(problem, seed, length):
    if not natural(length) or not len(seed) <= length <= MAX_TERMS:
        raise ValueError("length must cover the seed and be at most 2048")
    terms = seed.copy()
    if problem == "10":
        while len(terms) < length:
            terms.append(largest_prime_factor(sum(terms[-3:])))
    else:
        last = {}
        while len(terms) < length:
            index = len(terms) - 1
            previous = last.get(terms[index])
            last[terms[index]] = index
            terms.append(0 if previous is None else index - previous)
    return terms


def first_cycle(terms):
    seen = {}
    for index in range(len(terms) - 2):
        state = tuple(terms[index:index + 3])
        if state in seen:
            return {"start": seen[state], "period": index - seen[state]}
        seen[state] = index
    return None


def generate(payload):
    problem, seed = header(payload)
    terms = prefix(problem, seed, payload.get("length"))
    cycle = first_cycle(terms) if problem == "10" else None
    return {"schema": SCHEMA, "problem": problem, "seed": seed,
            "terms": terms, "cycle": cycle}


def verify(payload):
    problem, seed = header(payload)
    terms = payload.get("terms")
    if not isinstance(terms, list) or not all(map(natural, terms)):
        raise ValueError("terms must be an array of natural numbers")
    if terms != prefix(problem, seed, len(terms)):
        raise ValueError("terms do not follow the recurrence")
    if "cycle" not in payload:
        raise ValueError("missing cycle field")
    cycle = payload["cycle"]
    if cycle is not None:
        if problem != "10" or not isinstance(cycle, dict):
            raise ValueError("only problem 10 accepts a cycle witness")
        start, period = cycle.get("start"), cycle.get("period")
        if not natural(start) or not natural(period) or period == 0:
            raise ValueError("cycle requires a natural start and positive period")
        end = start + period
        if end + 3 > len(terms) or terms[start:start + 3] != terms[end:end + 3]:
            raise ValueError("cycle does not repeat an observed state")
    return {"ok": True, "terms": len(terms), "cycle": cycle is not None}


class OrbitHandler(BaseHTTPRequestHandler):
    def do_POST(self):
        operations = {"/v1/orbits/generate": generate, "/v1/orbits/verify": verify}
        operation = operations.get(self.path)
        if operation is None:
            self.reply(404, {"ok": False, "error": "unknown endpoint"})
            return
        try:
            size = int(self.headers.get("Content-Length", "0"))
            if not 0 < size <= 256 * 1024:
                raise ValueError("expected a JSON body up to 256 KiB")
            response = operation(json.loads(self.rfile.read(size)))
        except ValueError as error:
            self.reply(400, {"ok": False, "error": str(error)})
            return
        self.reply(200, response)

    def reply(self, status, result):
        body = json.dumps(result).encode()
        self.send_response(status)
        self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("operation", choices=("generate", "verify", "serve"))
    parser.add_argument("--port", type=int, default=8080)
    args = parser.parse_args()
    if args.operation == "serve":
        with HTTPServer(("127.0.0.1", args.port), OrbitHandler) as server:
            print(f"http://127.0.0.1:{server.server_port}", flush=True)
            try:
                server.serve_forever()
            except KeyboardInterrupt:
                return 0
        return 0
    operation = generate if args.operation == "generate" else verify
    try:
        result = operation(json.load(sys.stdin))
    except ValueError as error:
        print(json.dumps({"ok": False, "error": str(error)}))
        return 1
    print(json.dumps(result))
    return 0


if __name__ == "__main__":
    sys.exit(main())
