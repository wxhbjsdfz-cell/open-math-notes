#!/usr/bin/env python3
"""Exact counting, ranking and unranking for MO 516096 / OEIS A137550."""
from __future__ import annotations

import argparse
from collections.abc import Iterator, Sequence
from decimal import Decimal
from math import comb

from bijection import is_word, to_permutation, to_word


def rows(n: int, weight: int = 1) -> Iterator[list[int]]:
    """T(m,k) for 0 <= m <= n. Slot zero is unused except for T(0,0)."""
    if n < 0:
        raise ValueError("n must be nonnegative")
    a = [1]
    yield a
    for m in range(1, n+1):
        row = [0, a[-1]]
        prefix = 0
        for k in range(2, m+1):
            prefix += a[k-1]
            row.append(a[k-1] + weight * prefix)
        yield row
        a = row


def count(n: int, weight: int = 1) -> int:
    for row in rows(n, weight):
        pass
    return row[-1]


def distribution(n: int) -> Iterator[list[int]]:
    """Coefficient vectors by number of nonrecords, indexed starting at zero."""
    if n < 0:
        raise ValueError("n must be nonnegative")
    yield [1]
    a = [[1]]
    for m in range(1, n+1):
        b = [[], a[-1]+[0]*(m-len(a[-1]))]
        prefix = [0]*(m-1)
        for k in range(2, m+1):
            prefix = [x+y for x, y in zip(prefix, a[k-1])]
            b.append([x+y for x, y in zip(a[k-1]+[0], [0]+prefix)])
        a = b
        yield b[-1]


def path_totals(n: int, weight: int = 1) -> list[int]:
    """Direct path sum, intentionally slower than the triangle recurrence."""
    if n < 0:
        raise ValueError("n must be nonnegative")
    vals = [1]
    for size in range(1, n+1):
        total = 1  # all steps unmarked
        for j in range(size-1):
            m = size-j-1
            total += vals[j] * sum(comb(m, h)*comb(j+h-1, h-1)*weight**h
                                   for h in range(1, m+1))
        vals.append(total)
    return vals


def binomial_basis(kmax: int) -> list[list[int]]:
    """P_k(n) = sum_s c[k][s] binom(n,s) for every n >= 0."""
    if kmax < 0:
        raise ValueError("kmax must be nonnegative")
    coeffs = [[1]]
    for k in range(1, kmax+1):
        c = [0]*(2*k+1)
        for d in range(1, k+1):
            for s, x in enumerate(coeffs[k-d]):
                if not x:
                    continue
                scale = x * comb(s+d-1, s)
                for i in range(d):
                    c[s+2*d-i] += scale*comb(d-1, i)
        coeffs.append(c)
    return coeffs


def fixed(n: int, k: int) -> int:
    if n < 0 or k < 0:
        raise ValueError("n and k must be nonnegative")
    if k >= n:
        return int(k == n == 0)
    return sum(x*comb(n, i) for i, x in enumerate(binomial_basis(k)[k]))


class Index:
    """Zero-based order on valid permutations, by successive final word digits."""

    def __init__(self, n: int):
        self.n = n
        self.t = list(rows(n))
        self.size = self.t[-1][-1]

    def rank_word(self, w: Sequence[int]) -> int:
        if len(w) != self.n or not is_word(w):
            raise ValueError("invalid word for this index")
        offset = 0
        b = self.n
        for m in range(self.n, 0, -1):
            digit = w[m-1]
            if b == 1:
                b = m-1
            elif digit == 0:
                b -= 1
            else:
                t = self.t[m-1]
                offset += t[b-1] + sum(t[1:digit])
                b = digit
        return offset

    def unrank_word(self, rank: int) -> list[int]:
        if not 0 <= rank < self.size:
            raise ValueError("rank outside the zero-based range")
        b, w = self.n, [0]*self.n
        for m in range(self.n, 0, -1):
            if b == 1:
                b = m-1
                continue
            t = self.t[m-1]
            if rank < t[b-1]:
                b -= 1
            else:
                rank -= t[b-1]
                for digit in range(1, b):
                    if rank < t[digit]:
                        b = w[m-1] = digit
                        break
                    rank -= t[digit]
                else:
                    raise ArithmeticError("rank block not found")
        return w

    def rank(self, perm: Sequence[int]) -> int:
        return self.rank_word(to_word(perm))

    def unrank(self, rank: int) -> list[int]:
        return to_permutation(self.unrank_word(rank))


if __name__ == "__main__":
    par = argparse.ArgumentParser(description=__doc__)
    par.add_argument("command", choices=("count", "rank", "unrank", "fixed", "distribution"))
    par.add_argument("args", nargs="*", type=int)
    opt = par.parse_args()
    v = opt.args
    try:
        if opt.command == "rank":
            print(Decimal(Index(len(v)).rank(v)))
        elif opt.command == "count" and len(v) == 1:
            print(Decimal(count(v[0])))
        elif opt.command == "distribution" and len(v) == 1:
            print(*map(Decimal, list(distribution(v[0]))[-1]))
        elif opt.command == "fixed" and len(v) == 2:
            print(Decimal(fixed(*v)))
        elif opt.command == "unrank" and len(v) == 2:
            print(*Index(v[0]).unrank(v[1]))
        else:
            par.error("expected n, n k, n index, or a permutation as appropriate")
    except ValueError as err:
        par.error(str(err))
