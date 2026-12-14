#!/usr/bin/env python3
"""Exact positions of distinct primorial products among all primorial products.

Use integer arithmetic throughout, including upper bounds and selection.
Each multiplicity vector is unique, by taking differences of prime exponents.
"""
from __future__ import annotations

import argparse
from bisect import bisect_right
from collections.abc import Iterator
from itertools import takewhile
from math import isqrt


def primes() -> Iterator[int]:
    """Incremental trial division suffices for the short lists used here."""
    yield 2
    known = []
    p = 3
    while True:
        if all(p % q for q in takewhile(lambda q: q*q <= p, known)):
            known.append(p)
            yield p
        p += 2


def primorials(limit: int) -> list[int]:
    out = []
    x = 1
    for p in primes():
        x *= p
        if x > limit:
            return out
        out.append(x)
    raise RuntimeError("prime stream ended")


def _subset_list(factors: list[int], limit: int) -> list[int]:
    """All partial products without repetitions. Input factors are increasing."""
    out = [1]
    for f in reversed(factors):
        # Use only the pre-existing entries for the new factor.
        for i in range(len(out)):
            y = out[i] * f
            if y <= limit:
                out.append(y)
    out.sort()
    return out


def _pair_rank(a: list[int], b: list[int], limit: int) -> int:
    """Number of entries <= limit in the multiplication matrix a times b."""
    return sum(bisect_right(b, limit // x) for x in a if x <= limit)


def select_distinct(n: int) -> int:
    """Return the nth distinct-factor product, using two sorted subset lists."""
    if n < 1:
        raise ValueError("rank is one-based")
    if n == 1:
        return 1
    # Grow the *bit length* in bounded steps to avoid a very large overshoot.
    low = 1
    bits = 0
    while True:
        bits += 16
        high = 1 << bits
        factors = primorials(high)
        a = _subset_list(factors[1::2], high)
        b = _subset_list(factors[::2], high)
        if _pair_rank(a, b, high) >= n:
            break
        low = high
    # At each test use actual neighbouring products to tighten both bounds.
    # The invariant is D(low) < n <= D(high).
    while high - low > 1:
        mid = (low + high) // 2
        rank, prev, nxt = 0, 0, high
        for x in a:
            if x > mid:
                nxt = min(nxt, x)
                break
            j = bisect_right(b, mid // x)
            rank += j
            prev = max(prev, x*b[j-1])
            if j < len(b):
                nxt = min(nxt, x*b[j])
        if rank == n:
            return prev
        if rank + 1 == n:
            return nxt
        if rank < n:
            low = max(mid, nxt-1)
        else:
            high = prev
    return high


def _suffixes(factors: list[int], start: int, limit: int) -> Iterator[int]:
    """Unrestricted products on a suffix, emitted once each in DFS order."""
    if limit < 1:
        return
    yield 1
    stack = [(start, 1)]
    while stack:
        i, x = stack.pop()
        if i < len(factors):
            y = x * factors[i]
            if y <= limit:
                yield y
                # Further copies of this factor, or skip to the next one.
                stack.append((i+1, x))
                stack.append((i, y))


def _extend(prev: list[int], p: int, limit: int, cap: int) -> list[int]:
    """Truncated increasing merge of prev and p times the result itself."""
    if len(prev) == cap and p > prev[-1]:
        return prev
    out = []
    i = j = 0
    stop = limit + 1
    while len(out) < cap:
        a = prev[i] if i < len(prev) else stop
        b = p*out[j] if j < len(out) else stop
        if min(a, b) >= stop:
            break
        if a < b:
            out.append(a)
            i += 1
        else:
            out.append(b)
            j += 1
    return out


def count_all(limit: int, cap: int = 50000) -> int:
    """Count all products up to limit by their first overflowing prefix.

    cap changes time and memory consumption, never the answer. See Section 7
    of the paper. A suffix is streamed, not stored in a large sorted list.
    """
    if cap < 1:
        raise ValueError("cap must be positive")
    if limit < 1:
        return 0
    factors = primorials(limit)
    prev = [1]
    lost = 0
    for j, p in enumerate(factors):
        current = _extend(prev, p, limit, cap)
        if len(current) == cap:
            threshold = current[-1]
            least = p if current is prev else threshold + 1
            for suffix in _suffixes(factors, j+1, limit // least):
                # Number of vectors with the old prefix in prev and the new
                # prefix <= q. Exactly cap of these still fit in current.
                q = limit // suffix
                if current is prev:
                    # k=0 contributes precisely cap and cancels the subtraction.
                    q //= p
                    if q == 0:
                        continue
                else:
                    lost -= cap
                while q:
                    lost += bisect_right(prev, q) if q < prev[-1] else len(prev)
                    q //= p
        prev = current
    return lost + len(prev)


def count_split(limit: int, split: int = 3) -> int:
    """Independent static split for checking moderate limits."""
    if limit < 1:
        return 0
    if split < 0:
        raise ValueError("split must be nonnegative")
    factors = primorials(limit)
    small = sorted(_suffixes(factors[:split], 0, limit))
    return sum(bisect_right(small, limit // y)
               for y in _suffixes(factors, split, limit))


def position(n: int, cap: int | None = None) -> tuple[int, int]:
    """Return A129912(n), A363457(n). The default cap is a memory heuristic."""
    x = select_distinct(n)
    if cap is None:
        cap = min(3500000, max(32, 4*isqrt(isqrt(n**3))))
    return x, count_all(x, cap)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, help="one-based index, or threshold with --count")
    parser.add_argument("--cap", type=int, help="maximum stored prefix length")
    parser.add_argument("--count", action="store_true", help="count all products <= n")
    args = parser.parse_args()
    try:
        if args.count:
            print(count_all(args.n, args.cap if args.cap is not None else 50000))
        else:
            x, a = position(args.n, args.cap)
            print(f"n = {args.n}\nA129912(n) = {x}\nA363457(n) = {a}")
    except ValueError as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
