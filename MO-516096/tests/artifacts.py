#!/usr/bin/env python3
"""Check bilingual equations, tables, and every numerical example in Sections 1--5."""
from __future__ import annotations

import csv
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/"code"))
from bijection import active_groups, history, peel_history, to_word, to_permutation  # noqa: E402
from triangle import Index, binomial_basis, rows, distribution  # noqa: E402


def check(ok, note):
    if not ok:
        raise AssertionError(note)


def displays(language):
    src = (ROOT/"paper"/f"triangle{language}.tex").read_text(encoding="utf-8")
    for shared in ("growth", "distribution", "refs"):
        check(src.count(r"\input{" + shared + ".tex}") == 1, shared)
    # The labels in the move table, step sum and logical disjunction are localized.
    return [re.sub(r"\\text\{[^{}]+\}", "", e)
            for e in re.findall(r"\\\[(.*?)\\\]", src, re.S)]


def tabular(name):
    src = (ROOT/"paper"/f"{name}.tex").read_text(encoding="utf-8")
    return [[x.strip().rstrip("\\").strip().replace(r"\,", "").strip("$")
             for x in line.split("&")]
            for line in src.splitlines() if "&" in line][1:]


def check_tables():
    a, b = displays(""), displays("-zh")
    check(len(a) == 37 and a == b, ("display mismatch", len(a), len(b)))
    counts = list(distribution(10))[-1]
    rec = tabular("distribution")
    check(len(rec) == 1 and list(map(int, rec[0][1:])) == counts[::-1], rec)
    with (ROOT/"results"/"growth.csv").open() as stream:
        rd = csv.reader(stream)
        next(rd)
        data = {int(n): [f"{float(v):.6f}" for v in line] for n, *line in rd}
    printed = [[str(n), *data[n]] for n in (100, 500, 1000, 2000, 4000)]
    check(printed == tabular("growth"), "growth estimates")
    print(f"PASS {len(a)} displays across both papers and both printed tables")


def check_examples():
    a = list(rows(25))
    check([r[-1] for r in a[:11]] == [1, 1, 2, 5, 14, 43, 144, 522, 2030, 8398, 36714],
          "initial terms")
    check([r[1:] for r in a[1:5]] == [[1], [1, 2], [2, 2, 5], [5, 4, 6, 14]], "rows")
    check([r[-1] for r in a[24:]] == [2100678197412864, 15412129725384549], "endpoint")
    p, w = [3, 1, 5, 4, 2], [0, 1, 0, 1, 3]
    check(active_groups([1, 3, 2]) == [[0, 1], [3]], "groups")
    check(to_word(p) == w and to_permutation(w) == p, "example")
    check(peel_history(history(p)) == ([(0, 0), (0, 1)], [2, 2]), "path")
    check(Index(5).rank(p) == 26 and Index(5).unrank(26) == p, "example rank")
    check(binomial_basis(3) == [[1], [0, 0, 1], [0, 0, 0, 1, 2], [0, 0, 0, 0, 1, 6, 6]],
          "fixed-statistic polynomials")
    print("PASS example permutation, path, word, rank, polynomials and exact counts")


if __name__ == "__main__":
    check_tables()
    check_examples()
