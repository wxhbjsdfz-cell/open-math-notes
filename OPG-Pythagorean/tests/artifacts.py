"""Check the displayed equations, tables and worked paths in both editions."""
from ast import literal_eval
import csv
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/"code"))
from tree import Tree  # noqa: E402
from catalog import row  # noqa: E402
from lorentz import apply  # noqa: E402


def check(p, msg):
    if not p:
        raise ArithmeticError(msg)


def tex(stem):
    return (ROOT/"paper"/(stem+".tex")).read_text(encoding="utf-8")


def displays(s):
    for name in ("cases", "table", "refs"):
        check(s.count(r"\input{"+name+".tex}") == 1, ("missing input", name))
    return [re.sub(r"\\text\{[^{}]*\}", "", x) for x in re.findall(r"\\\[(.*?)\\\]", s, re.S)]


def rows(stem):
    for line in tex(stem).splitlines():
        if re.match(r"^(\d|\$\()", line) and "&" in line:
            yield [x.strip().rstrip("\\").strip().strip("$") for x in line.split("&")]


def main():
    en, zh = tex("trees"), tex("trees-zh")
    d = displays(en)
    check(d == displays(zh) and len(d) == 16, "display equations")
    small = Tree(5)
    samples = list(rows("cases"))
    check(len(samples) == 4, "examples")
    for start, i, m, end in samples:
        x, p = literal_eval(start), literal_eval(end)
        check(small.reduction(x)[0]+1 == int(i), x)
        check(x[-1]-p[-1] == int(m) and small.parent(x)[0] == p, x)
    path = small.path((8, 3, 2, 2, 9))
    check(path == [literal_eval(x) for x in re.findall(r"\([\d,]+\)", d[3])], "path")
    edge = [literal_eval(x) for x in re.findall(r"\([\d,]+\)", d[11])]
    tree = Tree(10)
    p, A = tree.parent(edge[1])
    check(p == tree.root == edge[0] and apply(A, p) == edge[1], "length ten")
    check(set(small.children(small.root)) == {(4, 2, 2, 1, 5), (4, 4, 4, 1, 7)}, "children")

    records = [json.loads(x) for x in (ROOT/"results/catalog.jsonl").read_text().splitlines()]
    index = {(e["mode"], e["n"]): row(e) for e in records}
    csv_rows = list(csv.reader((ROOT/"results/catalog.csv").read_text().splitlines()))[1:]
    check(csv_rows == [list(map(str, row(e))) for e in records], "catalog")
    table = list(rows("table"))
    check(len(table) == 9, "size table")
    for r in table:
        n = int(r[0])
        for m, cells in (("positive", r[1:5]), ("closed", r[5:9])):
            expected = list(map(str, index[m, n][2:6])) if (m, n) in index else ["--"]*4
            check(expected == cells, (n, m, cells))
    census = list(csv.DictReader((ROOT/"results/census.csv").read_text().splitlines()))
    entry = next(e for e in census if e["n"] == "5")
    check((entry["height"], entry["positive"], entry["closed"]) == ("100", "5568", "5932"),
          "counts")
    for source in (en, zh):
        for token in (r"5\,568", r"5\,932", r"$(4,2,2,1,5)$", r"$(4,4,4,1,7)$"):
            check(token in source, token)
    print("PASS both editions, 16 displays, 4 tests, 2 paths and 9 table rows")


if __name__ == "__main__":
    main()
