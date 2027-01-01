"""Append and check the two extra tables for the nine-site Lean drivers.

Given prices.bin, a metric9 directory and a scratch directory, check the
two signed certificates from extensions/added.json. Build tables.bin in
the appended order used by nineextract. The base file and combined file
are identified by the two input digests in runs/sha256.txt.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory
import subprocess

ROOT = Path(__file__).resolve().parents[1]


def check_file(path, number, expected, *, quiet=False):
    if path.stat().st_size != 36 * number:
        raise ValueError(f'Wrong length for {path}')
    h = sha256()
    with path.open('rb') as f:
        for block in iter(lambda: f.read(1 << 20), b''):
            h.update(block)
    if h.hexdigest() != expected:
        raise ValueError(f'Unexpected table order or content in {path}')
    if not quiet:
        print(path.name, number, 'rows', h.hexdigest(), flush=True)
    return h


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('prices', type=Path)
    p.add_argument('metric9', type=Path)
    p.add_argument('out', type=Path)
    p.add_argument('--charges', action='store_true',
                   help='verify the same appended prices with ninecharge')
    args = p.parse_args()
    digests = {}
    for line in (ROOT / 'runs' / 'sha256.txt').read_text().splitlines():
        if line.strip():
            digest, name = line.split(maxsplit=1)
            digests[name] = digest
    h = check_file(args.prices, 7254923, digests['prices.bin'], quiet=args.charges)
    docs = json.loads((args.metric9 / 'extensions' / 'added.json').read_text())
    if len(docs) != 2:
        raise ValueError('Expected exactly two supplementary certificates')
    lines, rows = [], []
    for record in docs:
        d = bytes(record['distance'])
        if len(d) != 36 or 0 in d or d in rows or 'rows' in record:
            raise ValueError('Invalid supplementary record')
        rows.append(d)
        v = [record['scale'], *d]
        for cut, weight in record['signed']:
            v.extend([cut, weight])
        if not all(type(x) is int for x in v):
            raise ValueError('Noninteger certificate entry')
        lines.append(' '.join(map(str, v)))
    # A valid proof for an unrelated price would leave one table uncovered.
    # Hash the exact bytes used to construct the two signed certificates.
    h.update(b''.join(rows))
    if h.hexdigest() != digests['tables.bin']:
        raise ValueError('Supplementary prices do not complete the recorded table')
    args.out.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=args.out) as tmp:
        proof = Path(tmp) / 'added.signed'
        proof.write_text('\n'.join(lines) + '\n')
        exe = ROOT / '.lake' / 'build' / 'bin' / ('ninecharge' if args.charges else 'ninegeneral')
        res = subprocess.run([str(exe), '--signed', str(proof)], check=True,
                             stdout=subprocess.PIPE, text=True)
        print(res.stdout, end='')
        if args.charges:
            if not res.stdout.startswith('signed certificates accepted 2 largest ratio '):
                raise ValueError('Unexpected number of charged certificates')
            return
        if res.stdout.strip() != 'accepted 2 signed certificates':
            raise ValueError('Unexpected number of accepted certificates')
        target = Path(tmp) / 'tables.bin'
        with args.prices.open('rb') as src, target.open('xb') as dst:
            shutil.copyfileobj(src, dst)
            dst.writelines(rows)
        check_file(target, 7254925, digests['tables.bin'])
        proof.replace(args.out / proof.name)
        target.replace(args.out / target.name)


if __name__ == '__main__':
    main()
