#!/usr/bin/env python3
"""Exact classification for period 15 and arbitrary subsets of unit-width delays.

Uses no optimization package.  Inputs are sets.json and covers.json. The three-delay
specialization can also be replayed separately by triples.py.
"""

import json
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from pathlib import Path

from periodic import integers, price_rays, require

N = 15
SITES = tuple(range(N))
DELAYS = tuple(range(1, N))
NATURAL = list(SITES)


def order_price(p):
    require(all(type(x) is int for x in p) and sorted(p) == NATURAL)
    return {d: sum(p.index(j) > p.index((j + d) % N) for j in SITES) - d for d in DELAYS}


def in_pattern_cone(core, rays):
    return all(sum(t[d - 1] for d in core) >= 0 for t in rays)


def pair(s):
    """Delete every complementary pair."""
    return tuple(d for d in s if N - d not in s)


def reduce_widths(core):
    # Enlarge by all possible disjoint complementary pairs before trying
    # to contradict full recovery. Each such pair has a direct copy code.
    w = Counter(d for d in DELAYS if N - d not in core)
    require(tuple(d for d in DELAYS if w[d] and not w[N - d]) == core)

    def split(d, parts):
        require(sum(parts) == d and all(0 < a < d for a in parts))
        amount = w.pop(d)
        for a in parts:
            w[a] += amount

    if core == (1, 3, 4, 9):
        split(2, [1, 1])
        require(2 not in w and 13 in w and w[1] >= 2 * w[13])
        w[1] -= 2 * w.pop(13)  # the two-step removal lemma
        for d, parts in [(5, [1, 4]), (7, [3, 4]), (8, [4, 4]), (10, [1, 9])]:
            split(d, parts)
        require(w == Counter({1: 3, 3: 2, 4: 5, 9: 2}))
    elif core in ((1, 2, 3, 6, 10), (1, 2, 3, 6, 7, 10)):
        for d in (2, 3, 4):
            split(d, [1] * d)
        split(7, [1, 6])
        if 8 in w:
            split(8, [1, 1, 6])
        split(11, [1, 10])
        target = {1: 14, 6: 3, 10: 2} if len(core) == 5 else {1: 12, 6: 2, 10: 2}
        require(w == Counter(target))
    require(all(type(d) is int and d in DELAYS and w[d] > 0 for d in w))
    return w


@lru_cache(None)
def orbit(a):
    return min(tuple(sorted((j + eps * i) % N for i in a)) for eps in (1, -1) for j in SITES)


def check_contradiction(case):
    core = tuple(case["core"])
    require(all(type(d) is int and d in DELAYS for d in core))
    w = reduce_widths(core)
    D = set(w)
    incoming = {N - d for d in D}
    W = sum(w.values())
    K = sum(d * w[d] for d in D)
    orders = case["orders"]
    for p in orders:
        prices = order_price(p)
        require(sum(prices[d] * w[d] for d in D) == 0, "order is not tight", p)

    expr = Counter()

    def const(value):
        expr["constant"] += value

    def F(a, c):
        if len(a) <= 1:
            const(c * len(a) * W)
        elif len(a) == N:
            const(c * K)
        else:
            expr["F", orbit(frozenset(a))] += c

    def G(a, c):
        require(0 not in a)
        a = a & (D | incoming)
        out = D & a
        inc = {N - d for d in incoming & a}
        if out == D or inc == D:
            const(c * W)
        elif not out or not inc or min(out) + min(inc) > N:
            # All wires used here coexist on a cut. Count both directions.
            const(c * (sum(w[i] for i in out) + sum(w[i] for i in inc)))
        else:
            key = min(tuple(sorted(a)), tuple(sorted(N - i for i in a)))
            expr["G", key] += c

    def close(a):
        h = set(a)
        while True:
            more = {
                i
                for i in SITES
                if i not in h
                and (all((i + d) % N in h for d in D) or all((i - d) % N in h for d in D))
            }
            if not more:
                return h
            h.update(more)

    def shared(a, x, y, order):
        # A positive directed bundle from the first endpoint to the last,
        # with A strictly between them in a cyclic rotation of a tight order.
        best = 0
        for i, j in [(x, y), (y, x)]:
            r = order.index(i)
            stop = (order.index(j) - r) % N
            if all(0 < (order.index(v) - r) % N < stop for v in a):
                best = max(best, w[(j - i) % N])
        require(best > 0, "no independent common bundle", a, x, y)
        return best

    for multiplier, tag, mask, *params in case["entropy"]:
        require(type(multiplier) in (int, str))
        c = Fraction(multiplier)
        require(c > 0)
        a = integers(mask, N)
        if tag in ("C", "J", "K"):
            require(not params and 0 not in a)
            F(a, c)
            F(a | {0}, -c)
            if tag == "J":
                const(c * W)
                G(a, -c)
            elif tag == "C":
                const(c * sum(w[d] for d in D - a))
            else:
                h = close(a)
                miss = min(sum(w[d] for d in D if eps * d % N not in h) for eps in [-1, 1])
                const(c * (0 if 0 in h else miss))
        elif tag in ("M", "m", "L"):
            require(len(params) == 1)
            x = integers(params[0], N)
            op = G if tag == "m" else F
            op(a | x, c)
            op(a, -c)
            if tag == "L":
                require(a and len(x) == 1 and not a & x)
                (i,) = x
                pos = [(j - i) % N for j in a]
                lower = sum(w[d] for d in D if d > max(pos))
                lower += sum(w[d] for d in D if N - d < min(pos))
                const(-c * lower)
        else:
            require(tag in ("S", "s", "I") and len(params) == (3 if tag == "I" else 2))
            x, y = (integers(b, N) for b in params[:2])
            require(not x & y)
            op = G if tag == "s" else F
            op(a | x, c)
            op(a | y, c)
            op(a, -c)
            op(a | x | y, -c)
            if tag == "I":
                idx = params[2]
                require(len(x) == len(y) == 1 and not a & (x | y))
                require(type(idx) is int and 0 <= idx < len(orders))
                const(-c * shared(a, next(iter(x)), next(iter(y)), orders[idx]))

    value = expr.pop("constant", 0)
    residual = {k: v for k, v in expr.items() if v}
    require(not residual and value < 0, core, value, list(residual.items())[:3])
    return core, value


def integer_covers():
    # Check decompositions directly on actual delay sets, independent of the
    # antisymmetry reduction and the extreme rays used in the classification.
    data = json.loads(Path(__file__).with_name("covers.json").read_text())
    found = set()
    for delays, denominator, words in data:
        d = tuple(delays)
        require(d not in found and tuple(sorted(set(d))) == d)
        require(all(type(i) is int and i in DELAYS for i in delays))
        require(type(denominator) is int and 0 < denominator <= 210)
        load = Counter()
        for copies, *steps in words:
            require(type(copies) is int and copies > 0)
            require(all(type(x) is int and x in d for x in steps) and sum(steps) == N)
            for x in steps:
                load[x] += copies
        require(load == Counter(dict.fromkeys(d, denominator)), "bad cover", d)
        found.add(d)
    require(len(found) == 1735)
    return found


def main():
    data = json.loads(Path(__file__).with_name("sets.json").read_text())
    rays = price_rays(N)
    require(len(rays) == 65)
    prices = [order_price(p) for p in data["orders"]]
    cases = set()
    row_count = 0
    for case in data["cases"]:
        core, value = check_contradiction(case)
        require(core not in cases)
        cases.add(core)
        row_count += len(case["entropy"])
        print(f"  core {core}   rows {len(case['entropy'])}   contradiction {value}")

    @lru_cache(None)
    def category(core):
        ok = in_pattern_cone(core, rays)
        rejected = any(sum(t[d] for d in core) < 0 for t in prices)
        require(not (ok and rejected))
        if ok:
            return "routing"
        if rejected:
            return "order"
        if core == (1, 4, 6):
            return "gap"
        require(core in cases, "uncovered core", core)
        return "entropy"

    covers = integer_covers()
    verified = set()
    totals = Counter()
    for k in DELAYS:
        count = Counter()
        for ds in combinations(DELAYS, k):
            core = pair(ds)
            group = category(core)
            require((ds in covers) == (group == "routing"), "cover disagreement", ds)
            count[group] += 1
            if group == "entropy":
                verified.add(core)
            require((group == "gap") == (core == (1, 4, 6)))
        if k == 3:
            require(count == Counter(routing=49, order=312, entropy=2, gap=1))
        totals.update(count)
        print(
            f"  {k:2d} delays   "
            + "   ".join(f"{g} {count[g]}" for g in ["routing", "order", "entropy", "gap"])
        )
    require(row_count == 2082 and len(prices) == 25)
    require(cases == verified and len(cases) == 15)
    require(totals == Counter(routing=1735, order=14545, entropy=87, gap=16))
    print(
        f"PASS   {sum(totals.values())} nonempty subsets   {len(rays)} price rays   "
        f"{len(prices)} orders   {row_count} entropy rows"
    )


if __name__ == "__main__":
    main()
