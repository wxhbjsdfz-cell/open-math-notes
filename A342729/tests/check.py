#!/usr/bin/env python3
"""Independent checks, including a binary Gaussian-integer implementation."""
from __future__ import annotations

import argparse
import hashlib
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "code"))
from self_numbers import count, cut, digit_sum, nth, rises  # noqa: E402

OEIS = "0005432aecd08ccd1231b2d2f2523db47617e544330f5b861855a7d679c22c14"


def require(ok, detail):
    if not ok:
        raise AssertionError(detail)


def gaussian_weight(k):
    """Divide x+iy by -1+i after removing the unique bit of the right parity."""
    x, y, total = k, 0, 0
    while x or y:
        bit = (x + y) % 2
        total += bit
        x -= bit
        x, y = (y - x) // 2, (-x - y) // 2
    return total


def paired_weight(k, b):
    """Independent two-digit reduction with an explicitly balanced residue."""
    total = 0
    while k:
        q = (k + b*(b-1)) // (b*b)
        low = k - b*b*q
        a, d = divmod(low, b)
        total += d - a
        k = q
    return total


def brute(b, limit):
    # Every k > limit produces a value > limit. Generate all possible k.
    seen = bytearray(limit + 1)
    for k in range(limit + 1):
        s = gaussian_weight(k) if b == 4 else paired_weight(k, b)
        require(digit_sum(k, b) == s, ("digit sum", b, k))
        if k + s <= limit:
            seen[k + s] = 1
    rank = 0
    for x in range(1, limit + 1):
        if not seen[x]:
            rank += 1
            require(nth(rank, b) == x, ("selection", b, rank, x))
        require(count(x, b) == rank, ("count", b, x, rank))
    return rank


def exact_tests():
    for b in range(2, 19):
        require(count(0, b) == 0, ("origin", b))
        brute(b, 70000 if b == 4 else 6000)
        up = 0
        for m in range(1000):
            require(rises(m, b) == up, ("rises", b, m))
            if b % 2 == 0:
                require(count(cut(m, b), b) == b//2 + (b-1)*up, ("cut", b, m))
            change = digit_sum(m+1, b) - digit_sum(m, b)
            require(change in (1, -b), ("jump", b, m))
            up += change == 1
        for rank in [1, 2, b, b*b-1, 10**9, 10**40+7, 10**90]:
            y = nth(rank, b)
            require(count(y-1, b) + 1 == count(y, b) == rank, ("inverse", b, rank))
    for fn, args in [(count, (5, 1)), (nth, (0,)), (digit_sum, (0, 0)),
                     (cut, (-1,)), (rises, (-1,))]:
        try:
            fn(*args)
        except ValueError:
            continue
        raise AssertionError(("bad input accepted", fn, args))
    require([count(10**k) for k in range(1, 9)] ==
            [5, 20, 155, 1507, 15008, 150007, 1500014, 15000011], "OEIS comments")
    print("PASS all prefixes and inverse ranks up to 70000 in radix -4")
    print("PASS other radices -2 through -18 up to 6000, plus large inverse tests")


def oeis(path):
    data = path.read_bytes()
    require(hashlib.sha256(data).hexdigest() == OEIS, "unexpected b-file snapshot")
    pairs = [tuple(map(int, line.split())) for line in data.splitlines()
             if line.strip() and not line.startswith(b"#")]
    require(len(pairs) == 10000, len(pairs))
    for j, (i, x) in enumerate(pairs, 1):
        require(j == i and x == nth(i), ("OEIS", i, x))
    print(f"PASS all {len(pairs)} entries of A342729, last value {pairs[-1][1]}")


def table():
    return "k,count_through_10_to_k,20H_minus_3N,nth_at_10_to_k\n" + "".join(
        f"{k},{count(10**k)},{20*count(10**k)-3*10**k},{nth(10**k)}\n"
        for k in (*range(1, 21), 25, 30, 40, 50, 75, 100))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--oeis", type=Path, help="optional A342729 b-file")
    parser.add_argument("--table", action="store_true", help="write CSV to stdout")
    args = parser.parse_args()
    if args.table:
        sys.stdout.write(table())
    else:
        exact_tests()
        require(table() == (ROOT / "results" / "powers.csv").read_text(), "stale CSV")
        if args.oeis:
            oeis(args.oeis)
