"""Finite exploratory checks for candidate propositions 09-2/3 and 11-2/3.

Usage from the repository root:
  c++ -O2 -std=c++17 research-round-12/stanley_terms_06_11.cpp -o /tmp/zushi-candidate-stanley
  /tmp/zushi-candidate-stanley > /tmp/zushi-candidate-stanley.txt
  python3 -B research-round-12/candidate_checks_06_11.py /tmp/zushi-candidate-stanley.txt

These finite checks do not establish the proposed universal statements.
"""

from bisect import bisect_right
from fractions import Fraction
from hashlib import sha256
from math import isqrt
from pathlib import Path
import sys


def prime_sieve(n: int) -> bytearray:
    prime = bytearray(b"\x01") * (n + 1)
    prime[:2] = b"\x00\x00"
    for p in range(2, isqrt(n) + 1):
        if prime[p]:
            prime[p * p :: p] = b"\x00" * ((n - p * p) // p + 1)
    return prime


def prime_graph_degree_check() -> None:
    cap = 500
    prime = prime_sieve(cap * cap)
    bad = []
    for n in range(6, cap + 1):
        for a in range(1, n + 1):
            degree = sum(
                prime[a * b - 1]
                for b in range(1, n + 1)
                if b != a and a * b >= 3
            )
            if degree < 2:
                bad.append((n, a, degree))
    assert bad == [(13, 13, 1)], bad
    print(f"09-3: n=6..{cap}, degree<2: {bad}")


class Flow:
    def __init__(self, nodes: int) -> None:
        self.graph: list[list[list[int]]] = [[] for _ in range(nodes)]

    def add(self, source: int, target: int, capacity: int) -> None:
        forward = [target, capacity, len(self.graph[target])]
        backward = [source, 0, len(self.graph[source])]
        self.graph[source].append(forward)
        self.graph[target].append(backward)

    def maximum(self, source: int, target: int) -> int:
        total = 0
        size = len(self.graph)
        while True:
            level = [-1] * size
            level[source] = 0
            queue = [source]
            for vertex in queue:
                for next_vertex, capacity, _ in self.graph[vertex]:
                    if capacity and level[next_vertex] < 0:
                        level[next_vertex] = level[vertex] + 1
                        queue.append(next_vertex)
            if level[target] < 0:
                return total
            cursor = [0] * size

            def augment(vertex: int, available: int) -> int:
                if vertex == target:
                    return available
                while cursor[vertex] < len(self.graph[vertex]):
                    edge = self.graph[vertex][cursor[vertex]]
                    next_vertex, capacity, reverse = edge
                    if capacity and level[next_vertex] == level[vertex] + 1:
                        pushed = augment(next_vertex, min(available, capacity))
                        if pushed:
                            edge[1] -= pushed
                            self.graph[next_vertex][reverse][1] += pushed
                            return pushed
                    cursor[vertex] += 1
                return 0

            while pushed := augment(source, size):
                total += pushed


def prime_graph_two_factor_check() -> None:
    cap = 200
    prime = prime_sieve(cap * cap)
    failures = []
    for n in range(6, cap + 1, 2):
        graph = Flow(n + 2)
        source, target = n, n + 1
        for odd in range(1, n + 1, 2):
            graph.add(source, odd - 1, 2)
            for even in range(2, n + 1, 2):
                if prime[odd * even - 1]:
                    graph.add(odd - 1, even - 1, 1)
        for even in range(2, n + 1, 2):
            graph.add(even - 1, target, 2)
        if graph.maximum(source, target) != n:
            failures.append(n)
    assert failures == [6], failures
    print(f"09-2: even n=6..{cap}, no bipartite 2-factor: {failures}")


def endpoint_bounds(a: list[int], k: int, width: int) -> tuple[int, int]:
    lower = upper = 0
    for left in range(0, k, width):
        right = min(k, left + width) - 1
        size = right - left + 1
        first = bisect_right(a, 2 * a[left] - a[k], 0, left)
        last = bisect_right(a, 2 * a[right] - a[k], 0, right)
        triangle = (left + right) * size // 2
        lower += triangle - size * last
        upper += triangle - size * first
    assert upper - lower <= width * (k - 1)
    return lower, upper


def stanley_checks(path: Path) -> None:
    raw = path.read_bytes()
    a = [int(line) for line in raw.splitlines()]
    assert len(a) >= 65537 and a[:2] == [0, 4]
    print(f"11: terms={len(a)}, sha256={sha256(raw).hexdigest()}")
    smallest_activation = None
    smallest_certificate = None
    for exponent in range(4, 16):
        k = 1 << exponent
        hole_k = a[k] - k - 3
        hole_double = a[2 * k] - 2 * k - 3
        delayed = sum(
            bisect_right(a, 2 * a[j] - a[k], 0, j)
            - bisect_right(a, 2 * a[j] - a[2 * k], 0, j)
            for j in range(k)
        )
        activation_ratio = Fraction(delayed, hole_double)
        width = max(1, k // (8 * exponent))
        lower_double, _ = endpoint_bounds(a, 2 * k, width)
        _, upper_k = endpoint_bounds(a, k, width)
        certified = Fraction(lower_double, hole_double) - Fraction(upper_k, hole_k)
        assert activation_ratio >= Fraction(1, 8), (k, activation_ratio)
        assert certified >= Fraction(607, 9990), (k, certified)
        if smallest_activation is None or activation_ratio < smallest_activation[1]:
            smallest_activation = (k, activation_ratio)
        if smallest_certificate is None or certified < smallest_certificate[1]:
            smallest_certificate = (k, certified)
        print(
            f"11: k={k}, delayed={delayed}, H_2k={hole_double}, "
            f"delayed/H_2k={activation_ratio}, width={width}, certified={certified}"
        )
    print(
        f"11: minimum delayed ratio={smallest_activation}; "
        f"minimum endpoint certificate={smallest_certificate}"
    )


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("pass the path to the generated S(0,4) terms")
    prime_graph_degree_check()
    prime_graph_two_factor_check()
    stanley_checks(Path(sys.argv[1]))
