#!/usr/bin/env python3
"""Regenerate the exact-rank table or the separate illustrative saddle table."""
from __future__ import annotations

import argparse
import csv
from math import expm1, log, sqrt
import sys

from primorial import position
from saddle import estimate, scaled_excess

INDICES = (1, 2, 3, 4, 5, 10, 100, 1000, 10000, 10001, 100000,
           1000000, 10000000, 100000000)


def rank_table(max_n: int, cap: int | None = None) -> None:
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(["n", "product", "rank", "log_rank_over_log_n", "scaled_excess",
                  "raw_relative_error", "corrected_relative_error"])
    for n in INDICES:
        if n > max_n:
            break
        x, a = position(n, cap)
        if n < 10:
            out.writerow((n, x, a, "", "", "", ""))
            continue
        _, u0 = estimate(n, False)
        _, u = estimate(n)
        data = [log(a)/log(n), scaled_excess(n, a),
                expm1(u0.log_count(False)-log(a)), expm1(u.log_count()-log(a))]
        out.writerow([n, x, a] + [f"{v:.12f}" for v in data])
        sys.stdout.flush()


def examples():
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(["log10_n", "estimated_log_rank_over_log_n", "estimated_scaled_excess"])
    for k in (8, 12, 32, 128, 256, 512, 1024):
        n = 10**k
        _, u = estimate(n)
        ratio = u.log_count()/log(n)
        excess = (ratio/sqrt(2)-1)*log(log(n))
        out.writerow((k, f"{ratio:.10f}", f"{excess:.10f}"))
        sys.stdout.flush()


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--max-n", type=int, default=INDICES[-1])
    p.add_argument("--cap", type=int)
    p.add_argument("--estimates", action="store_true")
    args = p.parse_args()
    if args.estimates:
        examples()
    else:
        rank_table(args.max_n, args.cap)
