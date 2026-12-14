#!/usr/bin/env python3
"""Regenerate the exact tables or the separate floating-point growth check."""
from __future__ import annotations

import argparse
import csv
from math import exp, log, log1p
import sys

from triangle import binomial_basis, distribution, rows


def saddle(n: int) -> float:
    """Positive solution of z exp(z/2)=n for n>0, via monotone bisection."""
    if n <= 0:
        raise ValueError("need n > 0")
    lo, hi = 0.0, 2*log1p(n)
    for _ in range(60):
        z = (lo+hi)/2
        if log(z)+z/2 < log(n):
            lo = z
        else:
            hi = z
    return (lo+hi)/2


def log_scale(n: int) -> float:
    z = saddle(n)
    return n*(z/2-1+2/z) + z*z/4 + 3*z/4 - 0.5*log(z+2)


def generate(which: str):
    out = csv.writer(sys.stdout, lineterminator="\n")
    if which == "counts":
        out.writerow(["n", "a_n"])
        for i, r in enumerate(rows(250)):
            out.writerow([i, r[-1]])
    elif which == "distribution":
        out.writerow(["n", "nonrecords", "count"])
        for i, row in enumerate(distribution(35)):
            out.writerows([i, k, a] for k, a in enumerate(row))
    elif which == "coefficients":
        out.writerow(["k", "s", "coefficient_of_binom_n_s"])
        for k, row in enumerate(binomial_basis(25)):
            out.writerows([k, s, v] for s, v in enumerate(row) if v)
    elif which == "growth":
        out.writerow(["n", "z_n", "a_n_over_scale", "successive_ratio_over_exp_half_z"])
        checkpoints = {10, 20, 50, 100, 200, 500, 1000, 2000, 4000}
        prior = 1
        for n, row in enumerate(rows(max(checkpoints))):
            a = row[-1]
            if n in checkpoints:
                z = saddle(n)
                out.writerow([n, f"{z:.9f}", f"{exp(log(a)-log_scale(n)):.9f}",
                              f"{a/prior*exp(-z/2):.9f}"])
                sys.stdout.flush()
            prior = a
    else:
        raise ValueError("unknown table")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("table", choices=("counts", "distribution", "coefficients", "growth"))
    generate(cli.parse_args().table)
