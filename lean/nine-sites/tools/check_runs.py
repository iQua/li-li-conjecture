"""Check that the recorded outputs of the programs cover everything `Runs` asks for.

Usage: check_runs.py DIR
DIR contains
  start.txt      output of ninestart
  visit/*.out    output of ninevisit (range and hard) and ninequick
  remove/*.out   output of nineremove (orbits and parts)
  extract/*.out  output of nineextract
Prints one line per field and exits with an error if anything is missing or failed.
"""
import collections, glob, sys

base = sys.argv[1]
ORDER = [0, 1, 3, 2, 9, 10, 11, 190, 191]
bad = 0


def report(name, ok, text):
    global bad
    bad += not ok
    print(("ok      " if ok else "MISSING ") + name + ": " + text)


def lines(kind):
    for name in sorted(glob.glob(f"{base}/{kind}/*.out")):
        for line in open(name):
            yield line.split()


w = open(base + "/start.txt").read().split()
n = int(w[1])
report("start", w[2:] == ["start", "true", "readers", "true"], f"{n} points")

# every point outside the removed orbits has an accepted line, and there is no failure
seen, failed = collections.Counter(), []
for w in lines("visit"):
    if w[0] == "V":
        seen[int(w[1])] += 1
    elif w[0] == "F":
        failed.append(int(w[1]))
want = set(range(n)) - set(ORDER)
report("visits", not failed and want <= set(seen),
       f"{len(want & set(seen))} of {len(want)} points, {len(failed)} failures")

# the removals: orbits, facets, and the homology of every part, for the same list of facets
orbits, steps, parts, wrong = collections.defaultdict(set), {}, collections.defaultdict(list), 0
for w in lines("remove"):
    if w[0] == "O":
        orbits["all"].add(int(w[1])) if w[3] == "true" else None
        wrong += w[3] != "true"
    elif w[0] == "S":
        wrong += w[2] != "true"
        steps[int(w[1])] = (int(w[4]), w[6])
    elif w[0] == "P":
        wrong += w[4] != "true"
        parts[int(w[1])].append((int(w[2]), int(w[3]), int(w[6]), w[8]))
for u in ORDER[1:]:
    size, digest = steps.get(u, (None, None))
    end, same = 0, True
    for lo, hi, m, h in sorted(parts[u]):
        same &= (m, h) == (size, digest)
        if lo <= end:
            end = max(end, hi)
    ok = size is not None and same and end >= size and u in orbits["all"]
    report(f"removal of {u}", ok, f"{size} facets, homology up to {min(end, size or 0)}, digest {digest}")
report("cuts", 0 in orbits["all"] and not wrong, f"{wrong} rejected lines")

# the tables at the points
got, failed = set(), 0
for w in lines("extract"):
    if w[0] == "E":
        lo, hi, good = map(int, w[1:4])
        if good == hi - lo:
            got |= set(range(lo, hi))
    elif w[0] == "F":
        failed += 1
report("points", not failed and set(range(n)) <= got, f"{len(got)} of {n} points, {failed} failures")
sys.exit(1 if bad else 0)
