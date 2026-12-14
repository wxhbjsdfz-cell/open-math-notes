"""Compute the deposited tables. No reference data required."""
import argparse
import csv
import io

from ppq import EDGES, LABELS, START
from rank import D, level_size


def rows():
    index = {s: i for i, s in enumerate(EDGES)}
    for s, edges in EDGES.items():
        signs = "".join("0" if s.zeros & b else "+" if s.allowed & b else "-"
                        for b in (1, 2, 4))
        yield (index[s], int(s.twin), int(s.trivial), signs, D.get(s, ""),
               *(index[edges[t]] if t in edges else "" for t in LABELS))


def levels():
    offset = 0
    p, q = 0, 1
    for k in range(101):
        size = level_size(k)
        boundary = 1 if k == 0 else (3**(k//2-1) if k % 2 == 0 else 0)
        yield k, size, offset, p if k else 1, boundary, 1+(k+1)**2//2
        offset += size
        p, q = q, p+2*q


def table(name):
    out = io.StringIO()
    writer = csv.writer(out, lineterminator="\n")
    if name == "states":
        writer.writerow(["state", "twin", "trivial", "signs", "D", *("Q"+str(t) for t in LABELS)])
        writer.writerows(rows())
    elif name == "levels":
        writer.writerow(["depth", "width", "offset", "twins", "trivial", "min_height"])
        writer.writerows(levels())
    elif name == "rows":
        for i, twin, trivial, signs, d, *cells in rows():
            strings = [str(i), str(twin), str(trivial), "$"+r"\,".join(signs)+"$",
                       "$"+str(d)+"$" if i else r"$\cdot$"]
            strings.extend(str(t) if t else r"$\cdot$" for t in cells)
            print(" & ".join(strings) + r"\\", file=out)
            if i == 0:
                print(r"\midrule", file=out)
    elif name == "widths":
        for k, w, o, twins, trivial, h in levels():
            if k > 10:
                break
            print(f"{k} & {o} & {w} & {twins} & {trivial} & {h}" + r"\\", file=out)
    else:
        raise ValueError("unknown table")
    if name in ("rows", "widths"):
        print(r"\bottomrule", file=out)
    return out.getvalue()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("name", choices=["states", "levels", "rows", "widths"])
    print(table(parser.parse_args().name), end="")
