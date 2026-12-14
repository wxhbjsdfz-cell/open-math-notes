#!/usr/bin/env python3
"""Compare displayed equations, numerical examples and their source CSVs."""
from __future__ import annotations

import csv
from math import log, sqrt
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/"code"))
from tables import INDICES, estimate  # noqa: E402


def displays(lang):
    tex = (ROOT/"paper"/f"primorial-ranks{lang}.tex").read_text(encoding="utf-8")
    # Only the words in the two introductory rows are translated.
    return [re.sub(r"\\text\{[^{}]+\}", "", e)
            for e in re.findall(r"\\\[(.*?)\\\]", tex, re.S)]


def check_paper():
    a, b = displays(""), displays("-zh")
    if len(a) != 38 or a != b:
        raise AssertionError(("paper display mismatch", len(a), len(b)))
    with (ROOT/"results"/"ranks.csv").open() as inp:
        rows = {int(r["n"]): r for r in csv.DictReader(inp)}
    if tuple(rows) != INDICES:
        raise AssertionError("rank table indices")
    tab = (ROOT/"paper"/"table.tex").read_text(encoding="utf-8")
    printed = [s for s in tab.splitlines() if s.startswith("$10^")]
    if len(printed) != 7:
        raise AssertionError("paper table length")
    for k, line in enumerate(printed, 2):
        row = rows[10**k]
        cells = [s.strip().rstrip("\\").strip().replace(r"\,", "").strip("$")
                 for s in line.split("&")]
        expected = [f"10^{k}", row["rank"]]
        for field, digits in [("log_rank_over_log_n", 5), ("scaled_excess", 5),
                              ("raw_relative_error", 6), ("corrected_relative_error", 6)]:
            expected.append(f"{float(row[field]):.{digits}f}")
        if cells != expected:
            raise AssertionError((cells, expected))
    print("PASS 38 displays agree across languages and 7 printed rows match ranks.csv")


def check_estimates():
    with (ROOT/"results"/"estimates.csv").open() as inp:
        rows = list(csv.DictReader(inp))
    if [int(r["log10_n"]) for r in rows] != [8, 12, 32, 128, 256, 512, 1024]:
        raise AssertionError("illustrative indices")
    for r in rows:
        k = int(r["log10_n"])
        n = 10**k
        # Increase the scaled-weight cutoff relative to the table generator.
        d, u = estimate(n, cutoff=75)
        b = u.log_count()/log(n)
        exc = (b/sqrt(2)-1)*log(log(n))
        errors = (b-float(r["estimated_log_rank_over_log_n"]),
                  exc-float(r["estimated_scaled_excess"]),
                  d.log_count()/log(n)-1, d.threshold/u.threshold-1)
        if max(map(abs, errors)) > 2e-10:
            raise AssertionError((k, errors))
    print("PASS all approximate rows through 10^1024 at a larger cutoff")


if __name__ == "__main__":
    check_paper()
    check_estimates()
