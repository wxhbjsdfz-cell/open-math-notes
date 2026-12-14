#!/usr/bin/env python3
"""Second exact check for the largest ranks, independent of primorial.py.

Expand multiplicities into binary digits. Use each primorial power P_j^(2^r)
at most once, in increasing order of that power. An independent binary search
on a merge diagonal determines how many old and new products to keep.
"""
from __future__ import annotations

from bisect import bisect_right
from math import isqrt
from pathlib import Path
import argparse
import csv


def generators(x):
    # Sieve through the first prime taking the product beyond x.
    top = max(8, 2*x.bit_length())
    while True:
        mask = bytearray([1])*(top+1)
        for p in range(2, isqrt(top)+1):
            if mask[p]:
                mask[p*p:top+1:p] = bytes((top-p*p)//p+1)
        w, out = 1, []
        for p in range(2, top+1):
            if mask[p]:
                w *= p
                if w > x:
                    return out
                out.append(w)
        top *= 2


def subset_products(g, bound):
    # Visiting large weights first keeps intermediate lists short.
    a = [1]
    for w in reversed(g):
        extra = [w*z for z in a if z <= bound//w]
        a.extend(extra)
    return sorted(a)


def verify_distinct(x, n):
    """A different split and a descending column pointer for the pair count."""
    g = generators(x)
    left = subset_products([w for i, w in enumerate(g) if i % 4 in (0, 3)], x)
    right = subset_products([w for i, w in enumerate(g) if i % 4 in (1, 2)], x)
    m = len(right)
    total = hits = 0
    for a in left:
        while m > 0 and a*right[m-1] > x:
            m -= 1
        total += m
        hits += int(m > 0 and a*right[m-1] == x)
    if (total, hits) != (n, 1):
        raise AssertionError(("distinct rank and multiplicity", n, total, hits))


def binary_factors(x):
    powers = []
    for y in generators(x):
        while y <= x:
            powers.append(y)
            y *= y
    return sorted(powers)


def quotas(a, y, limit, cap):
    """Choose lengths r,s so that a[:r] and y*a[:s] retain the first cap."""
    m = len(a)
    allowed = bisect_right(a, limit//y)
    if m+allowed <= cap:
        return m, allowed
    lo, hi = cap-m, allowed
    while lo < hi:
        # Can we keep at least s terms of the list scaled by y?
        s = (lo+hi+1)//2
        if y*a[s-1] < a[cap-s]:
            lo = s
        else:
            hi = s-1
    return cap-lo, lo


def suffix_quotients(weights, j, quotient, floor):
    """Yield floor(quotient/z) >= floor over subsets of weights[j:]."""
    yield quotient
    last = bisect_right(weights, quotient//floor, j)
    for i in range(j, last):
        yield from suffix_quotients(weights, i+1, quotient//weights[i], floor)


def count_binary(x: int, cap: int = 85000) -> int:
    if cap < 1:
        raise ValueError("cap must be positive")
    if x < 1:
        return 0
    powers = binary_factors(x)
    a, answer = [1], 0
    for j, y in enumerate(powers):
        r, s = quotas(a, y, x, cap)
        # For each of the two choices of the new bit, count the *rejected*
        # old prefixes directly, completing them with arbitrary later bits.
        for f, keep in ((1, r), (y, s)):
            if keep == len(a) or f*a[keep] > x:
                continue
            first = a[keep]
            for q in suffix_quotients(powers, j+1, x//f, first):
                answer += bisect_right(a, q, keep) - keep
        if s:
            merged = a[:r]
            merged.extend(y*a[i] for i in range(s))
            merged.sort()
            a = merged
    return answer + len(a)


def row(n, x, expected, cap):
    verify_distinct(x, n)
    # The distinct-rank check proves x occurs, exactly once, in both families.
    got = 1 + count_binary(x-1, cap)
    if got != expected:
        raise AssertionError(("all products rank", n, expected, got))
    print(f"PASS n={n} distinct endpoint and binary count below it, rank={got}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, default=100000)
    parser.add_argument("--cap", type=int, default=2500000)
    args = parser.parse_args()
    with (Path(__file__).resolve().parents[1]/"results"/"ranks.csv").open() as data:
        for entry in csv.DictReader(data):
            n = int(entry["n"])
            if n <= args.max_n:
                row(n, int(entry["product"]), int(entry["rank"]),
                    min(args.cap, max(16, isqrt(int(entry["rank"])))))
