#!/usr/bin/env python3
"""Reconstruct the three-step routings and schedules on a finite range."""

import json
import sys
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
import flow
import coding


def routes():
    print("Routing and binary schedules")
    first = {5: (379, 176), 6: (379, 179), 7: (441, 210), 8: (527, 252)}
    for m in range(3, 101):
        rate, size = flow.check(m, flow.paths(m), flow.denominator(m))
        coding.ternary(m)
        rounds = coding.binary(m, 3)
        flow.require(rounds == 6 + 3 * m - 2)
        if m <= 4:
            flow.require(
                (size, len({tuple(p) for _, p in flow.paths(m)}))
                == ((27, 27) if m == 3 else (24, 15))
            )
            continue
        flow.require(size == 12 * m - 1 - m % 2 and (rate == Fraction(22, 23)) == (m == 7))
        flow.require(rate >= Fraction(22, 23))
        cap = flow.denominator(m, True)
        flow.require(cap == rate.denominator * (1 + m % 2))
        r, size = flow.check(m, flow.paths(m, minimum=True), cap, distances=False)
        flow.require(r == rate and size < 12 * m)
        frame, bit = coding.thresholds(m)
        if m in first:
            flow.require((frame, bit) == first[m])
        if m <= 12:
            T = coding.binary(m, bit)
            flow.require(Fraction(2 * bit, T) > rate)
            print(f"  m={m}   routing {r}   minimum denominator {cap}   binary {2 * bit}/{T}")
    print("PASS   unrounded flow, price distances and coding for m=3..100")
    print("PASS   least denominators for m=5..100 and first strict bit schedules for m=5..12")


def witnesses():
    for m, capacity, sent in [(7, 46, 44), (8, 191, 183)]:
        data = json.loads((ROOT / f"G{m}.json").read_text())
        flow.require(data["m"] == m and data["capacity"] == capacity)
        route = data["paths"]
        rate, size = flow.check(m, route, capacity)
        flow.require(rate == Fraction(sent, capacity))
        flow.require(route == [[w, path] for w, path in flow.paths(m, minimum=True)])
        if m == 7:
            back = sum(w for w, path in route for x, y in zip(path, path[1:]) if (x, y) == (9, 8))
            flow.require(back == 15)
            flow.require([15, [1, 9, 8, 16]] in route)
        print(f"PASS   G{m}   {size} paths   {sent} units per demand   capacity {capacity}")
        route[0][0] += 1
        try:
            flow.check(m, route, capacity)
        except ValueError:
            continue
        raise ValueError("accepted an altered path weight", m)
    print("PASS   two altered witnesses rejected")


if __name__ == "__main__":
    if len(sys.argv) != 1:
        raise SystemExit("This checker takes no arguments.")
    witnesses()
    routes()
