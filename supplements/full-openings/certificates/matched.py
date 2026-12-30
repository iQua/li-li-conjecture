#!/usr/bin/env python3
"""Integer path checks for the matched edge and demand formula at 15 sites."""

import json
from collections import Counter
from fractions import Fraction
from itertools import combinations
from pathlib import Path

from periodic import require

N = 15
P = (0, 1, 2, 3, 2, 3, 2, 3, 4, 5, 4, 5, 4, 5, 6)
V = range(N)
ALL = set(combinations(V, 2))
EDGES, PAIRS = set(), set()
for i in V:
    for step in (1, 4, 6):
        if i + step < N:
            EDGES.add((i, i + step))
        else:
            PAIRS.add((i + step - N, i))
require(len(EDGES) == 34 and len(PAIRS) == 11)


def base_flow():
    """Check the 15-site flow directly, without the three-step generator."""
    data = json.loads(Path(__file__).with_name("base15.json").read_text())
    require(data["m"] == 5 and data["capacity"] == 56)
    base = [[w, *vs] for w, vs in data["paths"]]
    used, got = Counter(), Counter()
    add_load(used, got, base)
    require(used == Counter(dict.fromkeys(EDGES, 56)))
    require(got == Counter(dict.fromkeys(PAIRS, 54)))
    return base


def add_load(supply, need, route, factor=1):
    for w, *vs in route:
        require(type(w) is int and w > 0 and len(vs) >= 2)
        require(all(type(i) is int and i in V for i in vs))
        require(len(set(vs)) == len(vs))
        need[vs[0], vs[-1]] += w * factor
        for i, j in zip(vs, vs[1:]):
            supply[min(i, j), max(i, j)] += w * factor


def check_increments():
    # All distances in the unaugmented line, computed without the formula.
    dist = [[0 if i == j else 1000 for j in V] for i in V]
    for i, j in EDGES:
        dist[i][j] = dist[j][i] = 1 if j - i == 1 else 2
    for k in V:
        for i in V:
            for j in V:
                dist[i][j] = min(dist[i][j], dist[i][k] + dist[k][j])
    require(all(dist[i][j] == P[abs(i - j)] for i in V for j in V))
    require(sum(dist[i][j] for i, j in EDGES) == 54)
    require(sum(dist[i][j] for i, j in PAIRS) == 56)
    data = json.loads(Path(__file__).with_name("matched.json").read_text())
    witnesses = {}
    for row in data:
        e = tuple(row["edge"])
        require(e in ALL and sum(e) < N and e not in witnesses and row["scale"] == 1)
        f = tuple(N - 1 - i for i in reversed(e))
        route = row["paths"]
        witnesses[e] = route
        if f != e:
            witnesses[f] = [[w] + [N - 1 - i for i in reversed(vs)] for w, *vs in route]
    require(len(data) == 56 and set(witnesses) == ALL)
    for (a, b), route in witnesses.items():
        p = P[b - a]
        used, got = Counter(), Counter()
        add_load(used, got, route)
        cap = Counter(dict.fromkeys(EDGES, p))
        cap[a, b] += 2
        require(cap == used, "supply", a, b)
        require(got == Counter(dict.fromkeys(PAIRS, p)), "demand", a, b)
    print(
        f"PASS   {sum(len(d['paths']) for d in data)} weighted paths, 56 representatives, all 105 pairs"
    )
    return witnesses


def check_extension(witnesses, h, extra):
    # Retain the labels for the additional direct demands, even when their
    # endpoints coincide with those of an original demand.
    require(h > 0 and all(e in ALL and n >= 0 for e, n in extra.items()))
    c = sum(P[j - i] * v for (i, j), v in extra.items())
    p, s = 54 * h + c, 56 * h + c
    used, got = Counter(), Counter()
    add_load(used, got, base_flow(), h * h)
    for e, v in extra.items():
        add_load(used, got, witnesses[e], h * v)
        used[e] += p * v
    cap = Counter(dict.fromkeys(EDGES, h * s))
    cap.update({e: v * s for e, v in extra.items()})
    require(used == cap and got == Counter(dict.fromkeys(PAIRS, h * p)))
    return Fraction(p, s)


def main():
    witnesses = check_increments()
    a = (2, 3, 5, 7)
    per_pair = {d: (N - d) * P[d] + d * P[N - d] for d in a}
    require(tuple(per_pair.values()) == (36, 48, 50, 52))
    for k in range(5):
        for ds in combinations(a, k):
            extra = {e: 1 for e in ALL if any(e[1] - e[0] in (d, N - d) for d in ds)}
            actual = check_extension(witnesses, 1, extra)
            g = sum(per_pair[d] for d in ds)
            require(actual == Fraction(54 + g, 56 + g))
            print(f"  base plus {ds}   rate {actual}")
    check_extension(witnesses, 3, {(i, j): 1 + (i + 3 * j) % 5 for i, j in ALL})
    print("PASS   all 16 unit-width gaps and a weighted superposition")


if __name__ == "__main__":
    main()
