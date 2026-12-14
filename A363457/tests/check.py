#!/usr/bin/env python3
"""Independent integer and numerical cross-checks. No third-party imports."""
from __future__ import annotations

import argparse
from bisect import bisect_left, bisect_right
from hashlib import sha256
from itertools import accumulate
from math import expm1, isqrt, log
from pathlib import Path
import csv
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "code"))
from primorial import count_all, count_split, position, select_distinct  # noqa: E402
from saddle import PrimeLogs, estimate, scaled_excess  # noqa: E402

DIGESTS = {
    "129912": "0f31ebd4a62e128866f2402bb8daa205f090ba90034289ca2b5603dc6d6c1a04",
    "363457": "9ad4dcbee6395a9137ae5dc4409c8c5b360c600bfb1ce11b4e4769957935f97e",
    "025487": "1b51670aaec584e3a01dee8e82d7d777e83852ae01b39fa9ab3f1b674575d86b",
}


def require(truth, label):
    if not truth:
        raise AssertionError(label)


def sieve(bound):
    flags = bytearray([1]) * (bound+1)
    for i in range(2, isqrt(bound)+1):
        if flags[i]:
            flags[i*i:bound+1:i] = bytes((bound-i*i)//i+1)
    return [i for i in range(2, bound+1) if flags[i]]


def signatures(limit):
    """Generate by nonincreasing *prime* exponents. No prefix-cap recursion.

    If successive exponent drops, including the last drop to zero, are at
    most one, the product is a distinct-primorial product.
    """
    primes = sieve(1000)
    stack = [(1, 0, limit.bit_length(), True)]
    while stack:
        x, j, last, good = stack.pop()
        yield x, good and (last == 1 or j == 0)
        p = primes[j]
        for a in range(1, last+1):
            x *= p
            if x > limit:
                break
            stack.append((x, j+1, a, good and (j == 0 or last-a <= 1)))


def canonical(values):
    return "".join(f"{i} {x}\n" for i, x in enumerate(values, 1)).encode()


def reference_tables():
    """Enumerate whole families, with no b-file used as input."""
    # Count in two passes. The second uses only bins indexed by the much
    # smaller distinct-factor list. The sorted all-product list is avoided.
    bound = select_distinct(10_000)
    d = sorted(x for x, good in signatures(bound) if good)
    require(len(d) == 10_000 and d[-1] == bound, "distinct threshold")
    bins = [0]*len(d)
    for x, _ in signatures(bound):
        bins[bisect_left(d, x)] += 1
    ranks = list(accumulate(bins))
    full = sorted(x for x, _ in signatures(10**15))[:10001]
    require(len(full) == 10001, "prefix of unrestricted values")
    for i in [1, 2, 3, 17, 91, 500, 2048, 4095, 9000, 9999, 10000]:
        require(position(i) == (d[i-1], ranks[i-1]), ("rank sample", i))
    return {"129912": d, "363457": ranks, "025487": full}


def check_reference(directory):
    data = reference_tables()
    for number, values in data.items():
        # A025487's reference file has five trailing blank lines.
        body = canonical(values) + (b"\n"*5 if number == "025487" else b"")
        require(sha256(body).hexdigest() == DIGESTS[number], ("snapshot digest", number))
        if directory is not None:
            actual = (directory / f"b{number}.txt").read_bytes()
            require(body == actual, ("raw file", number))
        print(f"PASS A{number} reconstructed {len(values)} rows, last {values[-1]}")


def check_small():
    pairs = list(signatures(10**15))
    d = sorted(x for x, good in pairs if good)
    all_products = sorted(x for x, good in pairs)
    require(len(set(all_products)) == len(all_products), "unique products")
    for n, x in enumerate(d, 1):
        require(select_distinct(n) == x, ("distinct selector", n, x))
    trials = {0, 1, 2, 3, 4, 5, 6, 17, 96, 97, 100, 10**15}
    for x in all_products[:60] + all_products[::151]:
        trials.update((x-1, x, x+1))
    for x in sorted(trials):
        a = bisect_right(all_products, x)
        for cap in [1, 2, 7, 37, 50000]:
            require(count_all(x, cap) == a, ("threshold", x, cap, a))
        require(count_split(x, 2) == a, ("static split", x))
    for fn, args in [(select_distinct, (0,)), (count_all, (2, 0)),
                     (count_split, (5, -2)), (estimate, (9,))]:
        try:
            fn(*args)
        except ValueError:
            continue
        raise AssertionError(("invalid argument accepted", fn, args))
    print(f"PASS {len(d)} distinct products and {len(trials)} thresholds at five caps")


def check_saddle():
    logs = PrimeLogs()
    # The identity F_2(t) = F_infinity(t) - F_infinity(2t) holds for
    # all scaled cumulants. Compare it to the direct Bernoulli formulas.
    for t in (0.008, 0.03, 0.15, 0.4, 1.0):
        d, u, z = logs.point(t, True), logs.point(t, False), logs.point(2*t, False)
        for field in ("F", "K1", "V", "K3", "K4"):
            lhs = getattr(d, field)
            rhs = getattr(u, field) - getattr(z, field)
            require(abs(lhs-rhs) < 2e-12*(1+abs(lhs)), ("cumulant", field, t))
    for n in (10, 1000, 10000, 10**6, 10**8, 10**24):
        for correction in (True, False):
            d, u = estimate(n, correction)
            d2, u2 = estimate(n, correction, cutoff=76)
            require(abs(d.log_count(correction)-log(n)) < 2e-11, ("root", n))
            require(abs(d.threshold/u.threshold-1) < 2e-12, ("threshold", n))
            require(abs(u.log_count(correction)-u2.log_count(correction)) < 2e-11,
                    ("cutoff sensitivity", n))
            require(abs(d.t/d2.t-1) < 2e-12, ("cutoff t", n))
    print("PASS direct cumulants, root residuals and larger numerical cutoff")


def check_table(large=False, static=False):
    with (ROOT/"results"/"ranks.csv").open(newline="") as inp:
        rows = list(csv.DictReader(inp))
    for row in rows:
        n, x, a = (int(row[key]) for key in ("n", "product", "rank"))
        if large or n <= 100000:
            require(position(n) == (x, a), ("exact rank", n))
        if static and n <= 10**6:
            require(count_split(x, 3) == a, ("second method", n))
        if n < 10:
            continue
        d, u = estimate(n)
        d0, u0 = estimate(n, False)
        checks = {"raw_relative_error": expm1(u0.log_count(False)-log(a)),
                  "corrected_relative_error": expm1(u.log_count()-log(a)),
                  "log_rank_over_log_n": log(a)/log(n),
                  "scaled_excess": scaled_excess(n, a)}
        for key, value in checks.items():
            require(abs(float(row[key])-value) < 2e-10, (key, n))
    print("PASS table, exact rows through", rows[-1]["n"] if large else "100000")
    if static:
        print("PASS static factor split through n = 1000000")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--reference", action="store_true", help="rebuild the three OEIS tables")
    p.add_argument("--oeis", type=Path, help="compare to raw b-files in this directory")
    p.add_argument("--large", action="store_true", help="rerun all exact table rows")
    p.add_argument("--static", action="store_true", help="static split through n=10^6")
    args = p.parse_args()
    check_small()
    check_saddle()
    if args.reference or args.oeis:
        check_reference(args.oeis)
    check_table(args.large, args.static)
