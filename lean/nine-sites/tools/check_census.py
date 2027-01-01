"""Join the outputs of ninecensus and check that they are what `Census` asks for.

Usage: check_census.py DIR
DIR contains distinct.txt and part/*.out, written by run_census.sh. Prints the first line, one line
`C LO HI u v` for each block of 1000 points and the two sums. Exits with an error if a block is
missing or failed, or if a sum is not the number in `Census`.
"""
import glob, sys

base = sys.argv[1]
first = open(base + "/distinct.txt").read().split()
n = int(first[1])
ok = first == ["points", "1056368", "distinct", "true"]
print(" ".join(first))
blocks = sorted([line.split() for name in glob.glob(base + "/part/*.out") for line in open(name)],
                key=lambda w: int(w[1]))
end, vertices, rays = 0, 0, 0
for w in blocks:
    print(" ".join(w))
    lo, hi = int(w[1]), int(w[2])
    ok &= len(w) == 5 and w[0] == "C" and lo == end and lo < hi == min(n, lo + 1000)
    end = hi
    if w[0] == "C":
        vertices += int(w[3])
        rays += int(w[4])
ok &= end == n and vertices == 91726276684800 and rays == 2550642533560
print("vertices", vertices, "rays", rays)
print("complete" if ok else "NOT COMPLETE")
sys.exit(not ok)
