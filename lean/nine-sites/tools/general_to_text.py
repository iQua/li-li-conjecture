"""Rewrite the general certificates as plain lines of integers.

Usage: general_to_text.py output.txt weights/*.extra.json.gz
Signed certificates in the same files go to a second output, output.txt.signed.
"""
import gzip, json, sys

CODE = {"qord": 0, "qsum": 1, "budget": 2, "sub": 3, "mon": 4}
out, files = sys.argv[1], sys.argv[2:]
n = m = 0
with open(out, "w") as f, open(out + ".signed", "w") as g:
    for name in files:
        for z in json.loads(gzip.open(name).read()):
            if "rows" in z:
                words = [z["scale"], *z["distance"]]
                for k, op, *rest in z["rows"]:
                    words += [k, CODE[op], *rest]
                f.write(" ".join(map(str, words)) + "\n")
                n += 1
            else:
                words = [z["scale"], *z["distance"]]
                for w, a in z["signed"]:
                    words += [w, a]
                g.write(" ".join(map(str, words)) + "\n")
                m += 1
print("general", n, "signed", m)
