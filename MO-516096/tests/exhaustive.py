#!/usr/bin/env python3
"""Check against the two original definitions, independently of the counting rule."""
from __future__ import annotations

import argparse
from collections import Counter
from itertools import permutations, product
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/"code"))
from bijection import active_groups, history, is_word, to_permutation, to_word  # noqa: E402


def literal_permutation(p):
    """Quantify over all 312 triples and their possible witness pairs."""
    n = len(p)
    for i in range(n-2):
        for j in range(i+1, n-1):
            if p[j] > p[i]:
                continue
            for k in range(j+1, n):
                if p[j] < p[k] < p[i]:
                    if not any(p[l] > p[m] > p[i]
                               for l in range(j+1, k-1) for m in range(l+1, k)):
                        return False
    return True


def literal_word(w):
    if any(not 0 <= a <= i for i, a in enumerate(w)):
        return False
    if any(b != 0 and b <= a for a, b in zip(w, w[1:])):
        return False
    positions = [i for i, a in enumerate(w) if a]
    for i, j in zip(positions, positions[1:]):
        k = j-i-1
        if k > 0 and 1 <= w[j]-k <= w[i]:
            return False
    return True


def nonrecords(p):
    return sum(x < max(p[:i]) for i, x in enumerate(p) if i)


def check_level(n):
    seen, dist = set(), Counter()
    for p in permutations(range(1, n+1)):
        ok = literal_permutation(p)
        try:
            w = to_word(p)
        except ValueError:
            if ok:
                raise AssertionError(("valid permutation rejected", p))
            continue
        if not ok or not literal_word(w) or tuple(to_permutation(w)) != p:
            raise AssertionError(("forward map", p, w))
        r = nonrecords(p)
        if sum(x > 0 for x in w) != r or tuple(w) in seen:
            raise AssertionError(("statistic or duplicate", p, w))
        seen.add(tuple(w))
        dist[r] += 1
        # Check active sites by actual insertions into each valid permutation.
        sites = {gap for group in active_groups(p) for gap in group}
        for gap in range(n+1):
            child = (*p[:gap], 0, *p[gap:])
            if (gap in sites) != literal_permutation(child):
                raise AssertionError(("gap criterion", p, gap))
    for w in product(*(range(i+1) for i in range(n))):
        ok = literal_word(w)
        if is_word(w) != ok or (w in seen) != ok:
            raise AssertionError(("word set", w))
        if ok and tuple(to_word(to_permutation(w))) != w:
            raise AssertionError(("reverse map", w))
    print(f"PASS n={n} total={len(seen)} by nonrecords={dict(sorted(dist.items()))}", flush=True)
    return dist


def reject_malformed():
    for fn, arg in [(history, [1, 1]), (to_word, [3, 1, 2]), (to_word, [0]),
                    (to_permutation, [0, 2, 0]), (to_permutation, [0, 1, 1]),
                    (to_permutation, [0, 1, 0, 2]), (to_permutation, [0, -1])]:
        try:
            fn(arg)
        except ValueError:
            continue
        raise AssertionError(("accepted malformed input", fn, arg))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, default=8)
    args = parser.parse_args()
    reject_malformed()
    for size in range(args.max_n+1):
        check_level(size)
