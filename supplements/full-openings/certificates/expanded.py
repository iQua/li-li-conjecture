#!/usr/bin/env python3
"""Second replay of all entropy sums, on labelled sites and directed bundles.

Expand each average into its 2*n summands and keep a coefficient for each
literal entropy variable. This implementation uses no orbit representatives
and imports no code from the other verifiers. The main verifiers separately
check the combinatorial coverage and all reductions.
"""

import json
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import product
from math import lcm
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def require(test, *evidence):
    if not test:
        raise ValueError("invalid labelled entropy sum", *evidence)


def audit(n, w, rows, orders=(), t=()):
    nodes = set(range(n))
    a0 = set(w)
    arcs = {(u, (u + d) % n) for d in a0 for u in nodes}
    ins = {u: {e for e in arcs if e[1] == u} for u in nodes}
    outs = {u: {e for e in arcs if e[0] == u} for u in nodes}

    def d(e):
        return (e[1] - e[0]) % n

    def weight(e):
        return w[d(e)]

    K = sum(x * w[x] for x in w)
    allcuts = [{e for e in arcs if (e[1] - i) % n < d(e)} for i in nodes]
    require(all(sum(map(weight, h)) == K for h in allcuts))

    def backward(order):
        rank = dict(zip(order, range(n)))
        require(sorted(order) == list(range(n)))
        return {e for e in arcs if rank[e[1]] < rank[e[0]]}

    for p in orders:
        require(sum(map(weight, backward(p))) == K)
    # H variables are the actual labels pre-averaging.
    tally = defaultdict(int)

    def Hsites(s, c):
        if not s:
            return
        if len(s) == 1:
            for step in w:
                tally[step] += c
        elif s == nodes:
            for step in w:
                tally[step] += c * step
        else:
            tally[frozenset(s)] += c

    def Hwire(s, c):
        if not s:
            return
        r = perm[0]
        require(r not in s)
        es = frozenset(e for e in ins[r] | outs[r] if set(e) & s)
        if ins[r] <= es or outs[r] <= es:
            Hsites({r}, c)
        elif any(es <= cut for cut in allcuts):
            for e in es:
                tally[d(e)] += c
        else:
            tally["wires", es] += c

    def partial(r, k, c):
        # Determine unknowns by alternating local propagation over actual wires.
        known = {e for e in arcs if k.intersection(e)}
        while True:
            size = len(known)
            for u in nodes:
                if ins[u] <= known or outs[u] <= known:
                    known |= ins[u] | outs[u]
            if len(known) == size:
                break
        val = min(sum(map(weight, side - known)) for side in [ins[r], outs[r]])
        tally["const"] += c * val

    def shared(k, i, j, p, c):
        # Among common wires, check which can be read strictly after the
        # conditioning observations in a cyclic shift of the supplied tight order.
        cand = []
        for u, v in [(i, j), (j, i)]:
            if (u, v) not in arcs:
                continue
            h = p.index(u) + 1
            rot = p[h:] + p[:h]
            bwd = backward(rot)
            require(sum(map(weight, bwd)) == K)
            require(rot[-1] == u and (u, v) in bwd)
            if k <= set(rot[: rot.index(v)]):
                cand.append(weight((u, v)))
        require(cand, (i, j, k, p))
        tally["const"] -= c * max(cand)

    def delay(k, i, c):
        # Select all incident wires on the cut before the first observation
        # that are first read strictly after the last observation.
        rot = [(i + j) % n for j in range(1, n)]
        lo = min(map(rot.index, k))
        hi = max(map(rot.index, k))
        unconsumed = allcuts[rot[lo]]
        picked = {(u, v) for (u, v) in unconsumed if v not in rot[lo : hi + 1] and i in (u, v)}
        tally["const"] -= c * sum(map(weight, picked))

    den = lcm(*(Q(r[0]).denominator for r in rows))
    for h, sign in product(nodes, [-1, 1]):
        perm = tuple((h + sign * i) % n for i in range(n))

        def translate(mask, perm=perm):
            require(type(mask) is int and 0 <= mask < 1 << n)
            return {perm[i] for i in nodes if mask & (1 << i)}

        for mult, tag, *bits in rows:
            require(type(mult) in (str, int))
            c = Q(mult) * den
            require(c > 0 and c.denominator == 1)
            c = c.numerator
            if tag == "I":
                idx = bits.pop()
                require(type(idx) is int and 0 <= idx < len(orders))
            vals = [translate(m) for m in bits]
            r = perm[0]
            add = Hsites if tag.isupper() else Hwire
            if tag in ["C", "J", "K"]:
                (k,) = vals
                require(r not in k)
                Hsites(k, c)
                Hsites(k | {r}, -c)
                if tag == "C":
                    for e in outs[r] if sign == 1 else ins[r]:
                        if not k.intersection(e):
                            tally[d(e)] += c
                if tag == "J":
                    Hsites({r}, c)
                    Hwire(k, -c)
                if tag == "K":
                    partial(r, k, c)
            elif tag == "B":
                a, b = vals
                Hwire(a, c)
                Hwire(a & b, -c)
            elif tag in ["M", "m", "L"]:
                k, x = vals
                add(k | x, c)
                add(k, -c)
                if tag == "L":
                    (i,) = x
                    require(i not in k)
                    delay(k, i, c)
            else:
                require(tag in ["S", "s", "I"])
                k, x, y = vals
                require(x.isdisjoint(y))
                a = k | x
                b = k | y
                add(a, c)
                add(b, c)
                add(a & b, -c)
                add(a | b, -c)
                if tag == "I":
                    (i,) = x
                    (j,) = y
                    require(not k & (x | y))
                    p = [perm[u] for u in orders[idx]][::sign]
                    shared(k, i, j, p, c)
    scalar = den * 2 * n
    remaining = {
        key: v for key, v in tally.items() if type(key) is not int and key != "const" and v
    }
    require(not remaining, list(remaining.items())[:5])
    coeff = {k: Q(tally[k], scalar) for k in w}
    val = Q(tally["const"], scalar) + sum(v * w[k] for k, v in coeff.items())
    if t:
        require(not tally["const"] and all(coeff[k] == t[k - 1] for k in w), (coeff, t))
    else:
        require(val < 0, val)
    return val


def reduced(core):
    active = set(core)
    for i in range(1, 8):
        if not (active & {i, 15 - i}):
            active |= {i, 15 - i}
    w = Counter(active)
    if tuple(core) == (1, 3, 4, 9):
        require(w[13] == w[2] == 1)
        del w[2], w[13]
        for d in [5, 7, 8, 10]:
            step = {5: 4, 7: 4, 8: 4, 10: 9}[d]
            del w[d]
            w[step] += 1
            w[d - step] += 1
        require(w == {1: 3, 3: 2, 4: 5, 9: 2})
    if tuple(core) in [(1, 2, 3, 6, 10), (1, 2, 3, 6, 7, 10)]:
        w = Counter()
        for d in active:
            if d >= 10:
                w[10] += 1
                w[1] += d - 10
            elif d >= 6:
                w[6] += 1
                w[1] += d - 6
            else:
                w[1] += d
        require(w in [{1: 14, 6: 3, 10: 2}, {1: 12, 6: 2, 10: 2}])
    return w


def main():
    A = json.loads((ROOT / "certificates.json").read_text())
    B = json.loads((ROOT / "sets.json").read_text())
    T = json.loads((ROOT / "triples.json").read_text())
    groups = ([c for c in A if "entropy" in c], T["impossible"], B["cases"])
    require(tuple(sum(len(x["entropy"]) for x in g) for g in groups) == (471, 128, 2082))
    for c in A:
        if "entropy" in c:
            w = Counter(c["D"])
            if c.get("strip"):
                del w[c["strip"]]
            audit(c["n"], w, c["entropy"], t=c["t"])
    print("  all 471 small-period entropy rows passed in full dihedral expansion")
    for case in T["impossible"]:
        print("triple", case["D"], audit(15, Counter(case["D"]), case["entropy"]))
    for case in B["cases"]:
        print(
            "15-site",
            case["core"],
            audit(15, reduced(case["core"]), case["entropy"], case["orders"]),
        )
    print("PASS   all 2681 entropy rows checked on labelled sites and wires")


if __name__ == "__main__":
    main()
