#!/usr/bin/env python3
"""Independent algebraic, counting, rank and inverse checks, using standard Python."""
from __future__ import annotations

import argparse
import csv
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
from math import comb, log
from pathlib import Path
from random import Random
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/"code"))
from bijection import to_word, to_permutation, is_word, history, FRONT  # noqa: E402
from triangle import rows, distribution, binomial_basis, path_totals, Index  # noqa: E402
from tables import saddle  # noqa: E402


def check(test, note):
    if not test:
        raise AssertionError(note)


def question(nmax):
    """Literal two-row recurrence as posted, different from the prefix-sum update."""
    a = [None, 1]
    diagonal = [1, 1]
    for n in range(2, nmax+1):
        b = [None, a[-1], 2*a[1]]
        for k in range(3, n+1):
            b.append(b[-1]+2*a[k-1]-a[k-2])
        diagonal.append(b[-1])
        a = b
    return diagonal


def check_counts(path):
    diagonal = question(250)
    table = list(csv.reader((ROOT/"results"/"counts.csv").read_text().splitlines()))
    check(table[1:] == [[str(n), str(x)] for n, x in enumerate(diagonal)], "counts.csv")
    check([r[-1] for r in rows(250)] == diagonal, "triangle and question")
    check(path_totals(120) == diagonal[:121], "independent path sum")
    print("PASS 251 exact values via original recurrence, path sum through n=120")
    data = b"# A137550 (b-file synthesized from sequence entry)\n" + "".join(
        f"{i} {x}\n" for i, x in enumerate(diagonal[:25])).encode()
    check(sha256(data).hexdigest() ==
          "506bb804086fe423c56a47f6ec3c9156f01263ba283ddea0a77f61fcd53e26cd",
          "OEIS digest")
    if path is not None:
        check(path.read_bytes() == data, "OEIS file changed")
    print("PASS 25 OEIS entries including n=0")


def check_refinement():
    polynomials = list(distribution(70))
    for u in [-3, -1, 0, 1, 2, 5]:
        calculated = [sum(c*u**k for k, c in enumerate(row)) for row in polynomials]
        check(calculated == [r[-1] for r in rows(70, u)] == path_totals(70, u),
              ("specialization", u))
    basis = binomial_basis(25)
    for n, row in enumerate(polynomials):
        for k, data in enumerate(basis):
            c = sum(x*comb(n, j) for j, x in enumerate(data))
            check(c == (row[k] if k < len(row) else 0), ("polynomial", n, k))
            check(data[-1] > 0 and min(data) >= 0, ("degree", k))
    for filename, expected in [
            ("distribution", [(n, k, c) for n, row in enumerate(polynomials[:36])
                               for k, c in enumerate(row)]),
            ("coefficients", [(k, s, x) for k, row in enumerate(basis)
                              for s, x in enumerate(row) if x])]:
        with (ROOT/"results"/f"{filename}.csv").open() as stream:
            inp = csv.reader(stream)
            next(inp)
            check([tuple(map(int, r)) for r in inp] == expected, filename)
    print("PASS weighted paths, 26 fixed-statistic polynomials and stored tables")


def check_rank():
    for n in range(10):
        index = Index(n)
        last = None
        for k in range(index.size):
            w = index.unrank_word(k)
            p = index.unrank(k)
            key = tuple(reversed(w))
            check(last is None or last < key, ("order", n, k))
            last = key
            check(is_word(w) and index.rank_word(w) == index.rank(p) == k,
                  ("rank", n, k))
            check(to_word(p) == w and to_permutation(w) == p, ("inverse", n, k))
    rng = Random(137550)
    for n in (13, 25, 50, 100, 250):
        index = Index(n)
        for k in [0, index.size-1] + [rng.randrange(index.size) for _ in range(12)]:
            p = index.unrank(k)
            check(index.rank(p) == k, ("large rank", n, k))
            check(sum(x != FRONT for x in history(p)) == sum(x > 0 for x in to_word(p)),
                  ("statistic", n, k))
    for k in (-1, index.size):
        try:
            index.unrank(k)
        except ValueError:
            continue
        raise AssertionError("invalid rank accepted")
    print("PASS every rank through n=9 and deterministic round trips through n=250")


def check_growth_algebra():
    # Test the coefficient of 1/n after averaging over R=2+Poisson(z).
    # All identities below use exact rational arithmetic, independent of a_n.
    for u, z in product([Q(1, 2), Q(1), Q(3), Q(7, 3)], map(Q, range(1, 11))):
        er = z+2
        er2 = er**2+z
        efall = er2-er
        c = 1-efall/2+(er2-3*er+2)/u
        hprime = z/(2*u)+1/u-Q(1, 4)-1/(2*(z+2))
        total = c+er2*z/(2*(z+2))-er*2*z/(z+2)*hprime
        check(total == 0, ("Poisson cancellation", u, z))
        speed = z/(z+2)
        check(Q(1, 2)+speed*(Q(1, 2)-2/z**2) == 1-1/z, ("location", z))
        check(speed/z**2 == 1/(z*(z+2)), ("variance scale", z))
    for x in (1, 10, 100, 4000, 10**9):
        z = saddle(x)
        check(abs(log(z)+z/2-log(x)) < 1e-13, ("root", x))
    print("PASS rational checks of the Poisson cancellation and the two normal scales")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--oeis", type=Path)
    args = cli.parse_args()
    check_counts(args.oeis)
    check_refinement()
    check_rank()
    check_growth_algebra()
