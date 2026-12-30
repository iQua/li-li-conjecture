#!/usr/bin/env python3
"""Exact finite part of the periodic threshold proof. Python 3.9 or later.

Enumerate all extreme rays independently of the data file, verify the
order counts, check each entropy inequality as an exact formal sum,
and check the hypotheses and grouping counts for the two stream cases.
The arguments that justify these operations appear in the paper.
"""

import json
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import gcd
from pathlib import Path


def require(condition, *details):
    if not condition:
        raise ValueError("invalid periodic certificate", *details)


def dot(x, y):
    require(len(x) == len(y))
    return sum(a * b for a, b in zip(x, y))


def primitive(v):
    common = gcd(*v)
    require(common)
    return tuple(x // common for x in v)


@lru_cache(None)
def det(a):
    if not a:
        return 1
    return sum(
        (-1) ** j * c * det(tuple(r[:j] + r[j + 1 :] for r in a[1:]))
        for j, c in enumerate(a[0])
        if c
    )


def price_rays(n):
    # Direct enumeration of active inequalities in the original t-coordinates.
    m = (n - 1) // 2

    def expand(t):
        return tuple(
            t[i - 1] if 2 * i < n else -t[n - i - 1] if 2 * i > n else 0 for i in range(1, n)
        )

    basis = [expand(tuple(int(i == j) for j in range(m))) for i in range(m)]
    normals = set()
    for i in range(1, n):
        for j in range(i, n):
            k = n - i - j
            if k >= j:
                normals.add(tuple(t[i - 1] + t[j - 1] + t[k - 1] for t in basis))
    rays = set()
    # A pointed m-dimensional cone has m-1 independent active normals on a ray.
    for rows in combinations(sorted(normals), m - 1):
        v = tuple((-1) ** j * det(tuple(r[:j] + r[j + 1 :] for r in rows)) for j in range(m))
        if not any(v):
            continue
        for sign in (1, -1):
            x = tuple(sign * t for t in v)
            if all(dot(x, r) >= 0 for r in normals):
                rays.add(expand(primitive(x)))
    det.cache_clear()
    return rays


def integers(mask, n):
    require(type(mask) is int and 0 <= mask < 2**n)
    return frozenset(i for i in range(n) if (mask >> i) & 1)


def check_entropy(n, D, t, rows):
    # F is averaged over rotations and reflections, G is at a root averaged
    # over the same actions. A term is a tagged set, not an entropy value.
    D = frozenset(D)
    incoming = frozenset(n - d for d in D)
    total = Counter()

    def w(d, a):
        total["w", d] += a

    def F(S, a):
        if not S:
            return
        if len(S) == 1 or len(S) == n:
            for d in D:
                w(d, a * (1 if len(S) == 1 else d))
            return
        key = min(
            tuple(sorted((s0 + sign * j) % n for j in S)) for sign in [-1, 1] for s0 in range(n)
        )
        total["F", key] += a

    def G(S, a):
        require(0 not in S)
        S = S & (D | incoming)
        if D <= S or incoming <= S:
            for d in D:
                w(d, a)
        elif not (S & incoming):
            for d in S:
                w(d, a)
        elif not (S & D):
            for i in S:
                w(n - i, a)
        else:
            key = min(tuple(sorted(S)), tuple(sorted(n - i for i in S)))
            total["G", key] += a

    for entry in rows:
        multiplier, tag, bits, *extra = entry
        require(type(multiplier) in (str, int))
        a = Fraction(multiplier)
        require(a > 0)
        S = integers(bits, n)
        args = [integers(b, n) for b in extra]
        if tag in ("C", "J"):
            require(not args and 0 not in S)
            F(S, a)
            F(S | {0}, -a)
            if tag == "C":
                for d in D - S:
                    w(d, a)
            else:
                for d in D:
                    w(d, a)
                G(S, -a)
        elif tag == "B":
            require(len(args) == 1)
            G(S, a)
            G(S & args[0], -a)
        else:
            require(tag in ("M", "m", "S", "s"))
            op = F if tag.isupper() else G
            if tag in ("M", "m"):
                require(len(args) == 1)
                op(S | args[0], a)
                op(S, -a)
            else:
                require(len(args) == 2)
                x, y = args
                require(not x & y)
                op(S | x, a)
                op(S | y, a)
                op(S, -a)
                op(S | x | y, -a)
    if t is None:
        # Fixed unit widths. A negative constant contradicts the entropy sum.
        require(all(key[0] == "w" or x == 0 for key, x in total.items()))
        value = sum(total["w", d] for d in D)
        require(value < 0, "expected a contradiction", D, value)
        return value
    for d in D:
        w(d, -t[d])
    residue = {key: x for key, x in total.items() if x}
    require(not residue, (n, D, residue))


def check_price(n, case):
    tt = tuple(case["t"])
    require(len(tt) == n - 1 and all(type(x) is int for x in tt))
    t = (0,) + tt
    if "order" in case:
        p = case["order"]
        require(all(type(x) is int for x in p) and sorted(p) == list(range(n)))
        v = tuple(sum(p.index(j) > p.index((j + d) % n) for j in p) - d for d in range(1, n))
        require(primitive(v) == tt)
        return "order"
    D = tuple(case["D"])
    require(all(type(d) is int and 1 <= d < n for d in D))
    for d in range(1, n):
        # Every type can be relayed along strictly shorter steps with no
        # loss in its coefficient. Check both directions of the test.
        require((d in D) == all(t[i] + t[d - i] != t[d] for i in range(1, d)))
    require(D == tuple(sorted(set(D))) and 1 in D and D[-1] < n)
    if "strip" in case:
        require(n >= 5 and D[-1] == case["strip"] == n - 2 and 2 not in D)
        require(t[n - 2] + 2 * t[1] == 0)
        D = D[:-1]
    if "stream" in case:
        require(n == 12)
        require(
            (D, tuple(t[i] for i in D))
            in (((1, 3, 7), (1, 0, -2)), ((1, 2, 3, 7, 8), (2, 1, 0, -1, -2)))
        )
        # The two long types are replayed simultaneously when both are present.
        group_order = (0, 1, 2) if D == (1, 3, 7) else (0, 2, 1)
        for d in D:
            offset = d if d < 7 else n - d
            back = sum(group_order.index(i) > group_order.index((i + offset) % 3) for i in range(3))
            require(t[d] == (back if d < 7 else -back))
            if d >= 7:
                require(n - d + 1 <= min(j for j in D if j >= 7))
        return "stream"
    check_entropy(n, D, t, case["entropy"])
    return "entropy"


def check_periods():
    data = json.loads(Path(__file__).with_name("certificates.json").read_text())
    require(all(type(c["n"]) is int and 3 <= c["n"] <= 14 for c in data))
    found = set()
    totals = Counter()
    for n in range(3, 15):
        cases = [c for c in data if c["n"] == n]
        rays = price_rays(n)
        require(rays and len(rays) == len(cases))
        require(rays == {tuple(case["t"]) for case in cases})
        counts = Counter()
        for case in cases:
            counts[check_price(n, case)] += 1
            found.add((n, tuple(case["t"])))
        totals.update(counts)
        print(
            f"n={n:2d}   {len(rays):2d} rays   {counts['order']:2d} single orders   "
            f"{counts['entropy']:2d} entropy   {counts['stream']} stream"
        )
    require(len(data) == len(found) == 100)
    require(totals == Counter(order=72, entropy=26, stream=2))
    require(sum("strip" in c for c in data) == 3)
    require(sum(len(c.get("entropy", [])) for c in data) == 471)
    print(
        "100/100 price rays covered. Exact entropy rows checked:",
        sum(len(c.get("entropy", [])) for c in data),
    )


if __name__ == "__main__":
    check_periods()
