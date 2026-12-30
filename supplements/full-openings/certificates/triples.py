#!/usr/bin/env python3
"""Check all three-element subsets of {1,...,14} at period fifteen."""

import json
from fractions import Fraction
from itertools import combinations
from pathlib import Path

from periodic import check_entropy, require


def check():
    n = 15
    data = json.loads(Path(__file__).with_name("triples.json").read_text())
    possible = set(combinations(range(1, n), 3))
    known = (1, 4, 6)
    proved = {}

    def mark(d, reason):
        require(d in possible and d not in proved and d != known, "unexpected triple", d)
        proved[d] = reason

    for ds, weights in data["patterns"]:
        d = tuple(ds)
        mark(d, "routing")
        used = [0] * 3
        for num, *row in weights:
            require(len(row) == 3 and all(type(x) is int and x >= 0 for x in row))
            require(sum(x * y for x, y in zip(row, d)) == n)
            require(type(num) in (str, int) and Fraction(num) > 0)
            for j, x in enumerate(row):
                used[j] += Fraction(num) * x
        require(used == [1, 1, 1], d, used)

    for case in data["impossible"]:
        d = tuple(case["D"])
        mark(d, "entropy")
        val = check_entropy(n, d, None, case["entropy"])
        print("Incompatible with full recovery", d, "entropy sum", val)

    for p in data["orders"]:
        require(all(type(x) is int for x in p) and sorted(p) == list(range(n)))
        t = {d: sum(p.index(j) > p.index((j + d) % n) for j in p) - d for d in range(1, n)}
        for d in possible:
            if sum(t[x] for x in d) < 0 and proved.get(d) != "order":
                mark(d, "order")

    require(possible - set(proved) == {known})
    counts = tuple(list(proved.values()).count(tag) for tag in ["routing", "order", "entropy"])
    require(counts == (49, 312, 2), counts)
    print(
        "PASS   364 triples = 49 pattern routings + 312 order exclusions + 2 entropy exclusions + (1,4,6)"
    )


if __name__ == "__main__":
    check()
