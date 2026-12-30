#!/usr/bin/env python3
"""Check every finite certificate for the full-opening results offline."""

import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
import expanded
import matched
import periodic
import triples
import unit15


def data(name):
    return json.loads((ROOT / name).read_text(encoding="utf-8"))


def reject(function, *args):
    try:
        function(*args)
    except ValueError:
        return
    raise ValueError("altered certificate was accepted", function.__name__)


def negative_checks():
    # Work on fresh in-memory objects only. Every failure must be explicit,
    # even with optimization enabled in the interpreter.
    cases = data("certificates.json")
    c = next(c for c in cases if "order" in c)
    c["order"][0] = c["order"][1]
    reject(periodic.check_price, c["n"], c)
    c = next(c for c in cases if "entropy" in c)
    c["entropy"][0][0] = 0
    reject(periodic.check_price, c["n"], c)
    c = data("sets.json")["cases"][0]
    c["entropy"][0][0] = -1
    reject(unit15.check_contradiction, c)
    d = data("triples.json")["impossible"][0]
    reject(periodic.check_entropy, 15, d["D"], None, d["entropy"][1:])
    print("PASS   four in-memory mutations rejected")


def main():
    if len(sys.argv) != 1:
        raise SystemExit("This checker takes no arguments.")
    print("\n1. Full openings through period fourteen")
    periodic.check_periods()
    print("\n2. All unit-width sets at period fifteen")
    unit15.main()
    triples.check()
    print("\n3. Independent labelled-wire replay")
    expanded.main()
    print("\n4. Matched additions")
    matched.main()
    print("\n5. Negative controls")
    negative_checks()
    print("\nPASS   all full-opening certificates")


if __name__ == "__main__":
    main()
