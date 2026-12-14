"""Produce the exact certificate (JSON Lines) or the compact CSV table."""
import argparse
import json

from lorentz import apply, canonical, factor, valid
from orbits import shell, components
from tree import Tree


def records():
    for mode, bound in (("positive", 10), ("closed", 20)):
        for n in range(3, bound+1):
            tree = Tree(n, mode)
            entry = tree.data()
            if any(factor(a) != 1 or a[-1][-1] <= 0 for a in tree.matrices):
                raise ArithmeticError("invalid reduction matrix")
            for x in tree.ends:
                if not valid(x) or canonical(x) != x or tree.reduction(x) is not None:
                    raise ArithmeticError("invalid terminal")
                if x != tree.root:
                    p, M = tree.parent(x)
                    if p not in tree.ends or apply(M, p) != x:
                        raise ArithmeticError("invalid terminal link")
            marks = [(len(shell(v, 1)), components(v)) for v in tree.reps]
            # These elementary invariants happen to separate the orbits in
            # this range. They are not used as a general isometry criterion.
            if len(set(marks)) != len(marks):
                raise ArithmeticError("orbit invariants coincide")
            entry["invariants"] = marks
            yield entry


def row(e):
    links = e["terminal_links"]
    A = e["reduction_matrices"]
    return (e["mode"], e["n"], len(A), max(a[-1][-1] for a in A),
            len(e["terminals"]), len(e["orbit_representatives"]),
            sum(link["multiplier"] > 1 for link in links),
            e["root"][-1], e["cells"]["cuts"])


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--csv", action="store_true")
    args = p.parse_args()
    if args.csv:
        print("mode,n,matrices,max_time_entry,terminals,orbits,bridges,root_height,cuts")
    for record in records():
        if args.csv:
            print(",".join(map(str, row(record))), flush=True)
        else:
            print(json.dumps(record, separators=(",", ":")), flush=True)


if __name__ == "__main__":
    main()
