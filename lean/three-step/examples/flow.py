#!/usr/bin/env python3
"""Construct and check the routing in the three-delay family, using integers.

Run python3 flow.py 8 --export flow8.json or python3 flow.py --through 100.
No LP solver, network, or external data is used.  The checker rebuilds the
physical instance independently of the cyclic construction.
"""

import json
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from heapq import heappop, heappush
from itertools import chain, repeat
from math import gcd
from pathlib import Path


def require(condition, *detail):
    if not condition:
        raise ValueError(detail)


def words(m, minimum=False):
    """Yield (cyclic starting vertex, signed steps, integer multiplicity)."""
    n, low, high = 3 * m, m - 1, m + 1
    if m <= 4:
        # Multipliers of the step count vectors in the short-period proof.
        examples = {
            3: [(2, (1, 4, 4)), (4, (1, 2, 2, 4)), (1, (1, 1, 1, 2, 4))],
            4: [(2, (1, 1, 5, 5)), (1, (3, 3, 3, 3))],
        }
        for amount, steps in examples[m]:
            for i in range(n):
                yield i, steps, amount
        return

    gap = m - 4
    cap = 6 * m * (4 * m * m - 7 * m - 9)
    lap = 2 * (4 * m * m + 5 * m - 3)
    a, b, c = 8 * m - 3, 8 * m + 6, m + 3

    def exchange(j):
        group, r = divmod(j % n, m)
        return gap * (a * (m - 1 - 2 * r), -c - b * (m - 1 - r), c + b * r)[group]

    div = 6 * m * gcd(27, gap) if minimum else 1
    require(n * lap % div == 0, "periodic rounding", m)

    def error(i):
        # Numerator of the error on rounding (i+1)q/h upwards.
        return (-(i + 1) * lap) % div

    def adjusted(j):
        # Four errors have shifts L, 2m, -1 and m. Ceil the whole sum once.
        change = sum(error(j - d) for d in (low, 2 * m, -1, m))
        return (exchange(j) + change + div - 1) // div

    for i in range(n):
        # div=1 recovers the unrounded table at scale 6m.
        t = min(i + 1, n - 1 - i)
        d = int(t > 0) + min(t, low) + min(t, high)
        reverse = 6 * m * gap * d
        forward = cap - (m - 2) * lap - reverse - 12 * m * gap * (i == n - 1)
        local = lap + error(i) - error(i - 1)
        forward += error(i - (m - 2)) - error(i)
        require(all(w % div == 0 for w in (local, forward, reverse)), "integrality", m, i)
        local, forward, reverse = local // div, forward // div, reverse // div
        left = max(0, adjusted(i + 1))
        right = max(0, -adjusted(i + m))
        require(local > 0 and forward > left + right, "positivity", m, i)
        yield i, chain(repeat(1, m - 2), (high, high)), local
        yield i, (1, high, low, low), left
        yield i, (1, low, high, low), forward - left - right
        yield i, (1, low, low, high), right
        if reverse:
            yield i + 1, (-1, high, low, high), reverse


def paths(m, include_zero=False, minimum=False):
    """Cut each cyclic word at its unique positive wrap to get an ordinary path."""
    n = 3 * m
    for start, steps, mass in words(m, minimum):
        require(mass >= 0, m, start, mass)
        if not mass and not include_zero:
            continue
        v = start
        vs = []
        cut = None
        for step in steps:
            vs.append(v)
            v += step
            require(v >= 0, "negative wrap", m, start)
            if v >= n:
                require(cut is None, "two wraps", m, start)
                cut = len(vs)
                v -= n
        require(v == start and cut is not None, "bad cycle", m, start)
        yield mass, vs[cut:] + vs[:cut]


def instance(m):
    """Use the original line definition. Edges are stored with lower endpoint first."""
    n = 3 * m
    edges, pairs = set(), set()
    for v in range(n):
        for step in (1, m - 1, m + 1):
            if v + step < n:
                edges.add((v, v + step))
            else:
                pairs.add((v + step - n, v))
    require(len(edges) == 7 * m - 1 and len(pairs) == 2 * m + 1, "size")
    return edges, pairs


def price_check(m, edges, pairs):
    # Exact distances, grouped by source, using a binary heap.
    n = 3 * m
    near = [[] for _ in range(n)]
    price = 0
    for u, v in edges:
        w = 1 if v == u + 1 else m - 3
        near[u].append((v, w))
        near[v].append((u, w))
        price += w
    bill = 0
    for s in sorted({s for s, t in pairs}):
        dist = {s: 0}
        queue = [(0, s)]
        while queue:
            length, u = heappop(queue)
            if length != dist[u]:
                continue
            for v, w in near[u]:
                if v not in dist or dist[v] > length + w:
                    dist[v] = length + w
                    heappush(queue, (length + w, v))
        for u, t in pairs:
            if u == s:
                require(dist[t] == (3 * m - 9 if t - s == n - 1 else 2 * m - 5), m, s, t)
                bill += dist[t]
    require((price, bill) == (4 * m * m - 9 * m - 1, 4 * m * m - 7 * m - 9), m, price, bill)
    return Fraction(price, bill)


def check(m, route, cap, distances=True):
    """Audit actual paths, capacities in both directions, and the dual price bound."""
    edges, pairs = instance(m)
    sent, usage, back = Counter(), Counter(), Counter()
    count = 0
    require(type(cap) is int and cap > 0, "capacity")
    for w, vs in route:
        require(type(w) is int and w > 0, m, w)
        require(len(vs) >= 2 and len(vs) == len(set(vs)), "simple path", m, vs)
        require(all(type(x) is int for x in vs), "vertices")
        s, t = vs[0], vs[-1]
        require((s, t) in pairs, "unknown pair", m, s, t)
        sent[s, t] += w
        count += 1
        for u, v in zip(vs, vs[1:]):
            e = (min(u, v), max(u, v))
            require(e in edges, "unknown edge", m, e)
            usage[e] += w
            if u > v:
                require(u == v + 1, "reversed long edge", m, u, v)
                back[v] += w
    require(set(sent) == pairs and len(set(sent.values())) == 1, "demand totals", m)
    require(set(usage) == edges and set(usage.values()) == {cap}, "edge totals", m)
    rate = Fraction(next(iter(sent.values())), cap)
    if m < 5:
        require(rate == 1 and not back, "small case", m)
    else:
        p, s = 4 * m * m - 9 * m - 1, 4 * m * m - 7 * m - 9
        require(rate == Fraction(p, s), "rate", m, rate)
        if distances:
            require(rate == price_check(m, edges, pairs), "bound", m)
        # Count the crossing demands from their endpoints, without the d_i formula.
        delta = Counter()
        for u, v in pairs:
            delta[u] += 1
            delta[v] -= 1
        crossing = 0
        for i in range(3 * m - 1):
            crossing += delta[i]
            require(
                2 * back[i] * s == (s - p) * cap * crossing and 0 < back[i] < cap,
                "reverse load",
                m,
                i,
            )
    return rate, count


def denominator(m, minimum=False):
    if m < 5:
        require(not minimum, "least denominator theorem requires m >= 5")
        return {3: 9, 4: 4}[m]
    s = 4 * m * m - 7 * m - 9
    if minimum:
        h = gcd(s, m - 4)
        require(h == gcd(27, m - 4) and (4 * m * m + 5 * m - 3) % h == 0)
        return s // h
    return 6 * m * s


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("m", nargs="?", type=int)
    ap.add_argument("--through", type=int, help="test all parameters from 3 up to this value")
    ap.add_argument("--export", type=Path, help="save one checked path list as JSON")
    ap.add_argument("--read", type=Path, help="verify a previously exported list")
    ap.add_argument(
        "--minimum", action="store_true", help="use or require the least denominator for m >= 5"
    )
    ap.add_argument(
        "--skip-distances", action="store_true", help="omit the independent shortest path check"
    )
    args = ap.parse_args()
    if sum(x is not None for x in (args.m, args.through, args.read)) != 1:
        ap.error("provide m, --through, or --read")
    if args.export and args.m is None:
        ap.error("--export needs a single m")
    if args.read:
        data = json.loads(args.read.read_text())
        m = data["m"]
        require(type(m) is int and m >= 3, "parameter")
        if args.minimum:
            require(data["capacity"] == denominator(m, True), "expected least denominator", m)
        rate, n = check(m, data["paths"], data["capacity"], not args.skip_distances)
        print(f"PASS   m={m}   rate={rate}   paths={n}")
        return
    stop = args.through if args.through is not None else args.m
    start = 5 if args.minimum else 3
    if stop < start:
        ap.error(f"m must be at least {start}")
    for m in range(args.m or start, stop + 1):
        route = paths(m, minimum=args.minimum)
        if args.export:
            route = list(route)
        cap = denominator(m, args.minimum)
        rate, n = check(m, route, cap, not args.skip_distances)
        print(f"PASS   m={m}   vertices={3 * m}   rate={rate}   paths={n}   capacity={cap}")
        if args.export:
            args.export.write_text(json.dumps({"m": m, "capacity": cap, "paths": route}) + "\n")


if __name__ == "__main__":
    main()
