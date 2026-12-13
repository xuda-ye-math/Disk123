"""Recover the exact certificate from the printed data in supplement/*.tex.

Requires Python 3.10 or later. Run without options for a read-only check.
With --export DIR it writes the two recovered files in a new directory.
The input arrays are used only for the final byte comparison.
"""
from __future__ import annotations

import argparse
import hashlib
from itertools import combinations_with_replacement, product
from pathlib import Path
import re

HOME = Path(__file__).resolve().parent
TEX = HOME / 'supplement'
DIGITS = '123'
PAIRS = [''.join(p) for p in combinations_with_replacement(DIGITS, 2)]
TRIPLES = [''.join(p) for p in product(DIGITS, repeat=3)]
DIGESTS = {
    'fees.txt': 'd45a22b2ba3555279d1e7982201e4b6b521b67c006c24f098a094d7b40c956a6',
    'geometry.txt': '74677b3652226509d77ac3d44f64d0c5991e18be316c0136ea515479f6b35924',
}


def require(ok: bool, context: object) -> None:
    if not ok:
        raise ValueError(context)


def rows(file: str) -> list[list[str]]:
    lines = (TEX / f'{file}.tex').read_text().splitlines()
    return [[c.strip().strip('$') for c in line.removesuffix(r'\\').split('&')]
            for line in lines if line.endswith(r'\\')]


def pack(matrix: list[list[int]]) -> bytes:
    return ''.join(' '.join(map(str, row)) + '\n' for row in matrix).encode('ascii')


def profiles() -> bytes:
    values: dict[tuple[int, str], list[int]] = {}
    for panel in (1, 2):
        groups, header, *body = rows('profiles-' + str(panel))
        order = [re.search(r'\$(\d\d)\$', c)[1] for c in groups[1:]]
        require(order == PAIRS[3 * (panel - 1):3 * panel], order)
        require(header == ['m'] + ['f_{ij;1}', 'f_{ij;2}', 'f_{ij;3}', r'\eta_{ij}'] * 3, header)
        require(len(body) == 41, panel)
        for m, row in enumerate(body):
            require(len(row) == 13 and int(row[0]) == m, row)
            for a, pair in enumerate(order):
                values[m, pair] = list(map(int, row[4*a+1:4*a+5]))
    matrix = []
    for m in range(41):
        cols = [values[m, pair] for pair in PAIRS]
        matrix.append([5*m] + [x for col in cols for x in col[:3]] + [c[3] for c in cols])
    return pack(matrix)


def vertex_data() -> bytes:
    header, *body = rows('shares')
    require(header == ['i'] + PAIRS, header)
    require([a[0] for a in body] == list(DIGITS), 'share labels')
    matrix = [list(map(int, row[1:])) for row in body]
    require(all(len(row) == 6 for row in matrix), 'share row')
    upper = {}
    for kl in PAIRS:
        entries = rows('transfers-' + kl)
        require(len(entries) == 41, kl)
        for block, cols in ((entries[:14], TRIPLES[1:14]), (entries[14:], TRIPLES[14:])):
            head, *body = block
            require(head == [r'iab\backslash jcd'] + cols, head)
            require([a[0] for a in body] == [x for x in TRIPLES if x < cols[-1]], kl)
            for x, *cells in body:
                for y, cell in zip(cols, cells, strict=True):
                    require(bool(cell) == (x < y), (kl, x, y))
                    if cell:
                        upper[kl, x, y] = int(cell)
    require(len(upper) == 6 * 351, len(upper))

    def entry(i, j, k, l, a, b, c, d):
        if k > l:
            k, l, a, b, c, d = l, k, b, a, d, c
        x, y = i + a + b, j + c + d
        if x == y:
            return 0
        return upper[k+l, x, y] if x < y else -upper[k+l, y, x]

    for i, j, k, l, a, b, c, d in product(DIGITS, repeat=8):
        v = entry(i, j, k, l, a, b, c, d)
        require(v == entry(i, j, l, k, b, a, d, c), 'opposite swap')
        require(v == -entry(j, i, k, l, c, d, a, b), 'edge reversal')
    require(entry(*'12332233') == 3442 and entry(*'13223333') == 6500, 'example')
    for prefix in product(DIGITS, repeat=6):
        matrix.append([entry(*prefix, c, d) for c, d in product(DIGITS, repeat=2)])
    return pack(matrix)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--export', type=Path, help='create a directory for the two recovered files')
    parser.add_argument('--compare', type=Path, help='directory containing geometry.txt and fees.txt')
    args = parser.parse_args()
    result = {'geometry.txt': profiles(), 'fees.txt': vertex_data()}
    print('PASS  Reconstructed 984 knot values, 18 shares and 6561 directed transfers.')
    for name, data in result.items():
        sha = hashlib.sha256(data).hexdigest()
        require(sha == DIGESTS[name], name + ' checksum')
        print(f'PASS  {name}  SHA-256 {sha}')
    compare = args.compare
    if compare is None:
        for cert in (HOME / 'certificate', HOME.parent / 'Pseudo-Proofs/certificate'):
            if (cert / 'data').is_dir():
                compare = cert / 'data'
                break
    if compare is not None:
        for name, data in result.items():
            require(data == (compare / name).read_bytes(), name + ' byte comparison')
        print('PASS  Both files match the standalone certificate byte for byte.')
    if args.export is not None:
        args.export.mkdir(parents=True, exist_ok=False)
        for name, data in result.items():
            (args.export / name).write_bytes(data)


if __name__ == '__main__':
    main()
