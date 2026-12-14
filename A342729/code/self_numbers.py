#!/usr/bin/env python3
"""Exact counting and selection of self numbers in radix -b, b >= 2.

All functions use integer arithmetic. A342729 is the default b=4.
The prefix count includes both 1 and the supplied upper endpoint.
"""
from __future__ import annotations

import argparse
from collections.abc import Callable


def _check(b: int) -> None:
    if not isinstance(b, int) or b < 2:
        raise ValueError("the radix is -b with integer b >= 2")


def digit_sum(n: int, b: int = 4) -> int:
    """Sum the digits of any signed integer in radix -b."""
    _check(b)
    total = 0
    while n:
        n, digit = divmod(n, b)
        total += digit
        n = -n
    return total


def cut(m: int, b: int = 4) -> int:
    """Last cutoff before the possible run associated with m."""
    _check(b)
    if m < 0:
        raise ValueError("block index must be nonnegative")
    return b * b * m + digit_sum(m, b) + b


def rises(m: int, b: int = 4) -> int:
    """Number of j in [0,m) satisfying s(j+1) = s(j)+1."""
    _check(b)
    if m < 0:
        raise ValueError("block index must be nonnegative")
    return (b * m + digit_sum(m, b)) // (b + 1)


def _last_true(hi: int, pred: Callable[[int], bool]) -> int:
    """For a decreasing predicate, pred(0) is true and pred(hi) is false."""
    lo = 0
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if pred(mid):
            lo = mid
        else:
            hi = mid
    return lo


def count(n: int, b: int = 4) -> int:
    """Return the number of positive self numbers <= n."""
    _check(b)
    if n <= 0:
        return 0
    if b % 2 or n < b:
        return (n + 1) // 2
    m = _last_true(n // (b*b) + 1, lambda j: cut(j, b) <= n)
    hits = b // 2 + (b - 1) * rises(m, b)
    if digit_sum(m + 1, b) == digit_sum(m, b) + 1:
        hits += min(b - 1, (n - cut(m, b) + 1) // 2)
    return hits


def nth(index: int, b: int = 4) -> int:
    """Return the self number of the given one-based rank."""
    _check(b)
    if index < 1:
        raise ValueError("rank is one-based")
    if b % 2 or index <= b // 2:
        return 2 * index - 1
    group, offset = divmod(index - b // 2 - 1, b - 1)
    # rises(j) >= b*j/(b+1). At this upper endpoint it exceeds group.
    high = group * (b + 1) // b + 1
    m = _last_true(high, lambda j: rises(j, b) <= group)
    return cut(m, b) + 1 + 2 * offset


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("operation", choices=("count", "nth", "sum"))
    parser.add_argument("n", type=int)
    parser.add_argument("--base", type=int, default=4, metavar="B",
                        help="use radix -B (B >= 2, default 4)")
    args = parser.parse_args()
    try:
        f = {"count": count, "nth": nth, "sum": digit_sum}[args.operation]
        print(f(args.n, args.base))
    except ValueError as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
