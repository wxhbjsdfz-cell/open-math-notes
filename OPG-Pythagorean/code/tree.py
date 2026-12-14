"""Construct and navigate a tree of primitive Pythagorean n-tuples.

Run "python3 code/tree.py --help" from the problem directory. Dependencies
are the Python standard library and the three modules beside this file.
"""
import argparse
import json
from functools import lru_cache

from cover import build
from lorentz import (adjoint, apply, canonical, dot, eye, factor, multiply,
                     normalize_matrix, plus, scale, transvection, valid)
from orbits import connect


def arrangements(legs, signed=False):
    """Distinct permutations, optionally with independent signs."""
    if not legs:
        yield ()
        return
    for i, a in enumerate(legs):
        if i and legs[i-1] == a:
            continue
        for x in ((a, -a) if a and signed else (a,)):
            for suffix in arrangements(legs[:i]+legs[i+1:], signed):
                yield (x,)+suffix


def potential_children(v, inverse, positive):
    """Apply the inverse to signed permutations of v, pruning by inequalities.

    Every row c of the test system requires c.(y,t) >= lower. A partial
    assignment can be pruned if even its best completion fails a test.
    """
    d, t = len(v)-1, v[-1]
    tests = [(plus(inverse[i], inverse[i+1], -1), 0) for i in range(d-1)]
    tests.extend(((inverse[-2], int(positive)), (inverse[-1], t+1)))
    rows = [r[:-1] for r, _ in tests]
    initial = tuple(limit-r[-1]*t for r, limit in tests)
    tails = [[tuple(sorted(map(abs, row[k:]), reverse=True)) for row in rows]
             for k in range(d+1)]

    def search(chosen, pool, needs):
        i = len(chosen)
        if any(b > 0 and dot(c, pool) < b for c, b in zip(tails[i], needs)):
            return
        if not pool:
            yield apply(inverse, chosen+(t,))
            return
        for j, a in enumerate(pool):
            if j and pool[j-1] == a:
                continue
            for y in ((a, -a) if a else (0,)):
                bounds = tuple(b-y*c[i] for b, c in zip(needs, rows))
                yield from search(chosen+(y,), pool[:j]+pool[j+1:], bounds)

    yield from search((), v[:-1], initial)


@lru_cache(maxsize=32)
def prepare(n, positive):
    matrices, ends, stats = build(n-1, positive)
    root, links, reps = connect(ends)
    return matrices, ends, stats, root, links, reps


def injection(n):
    """Integral isometry sending the closed ordered chamber strictly inside."""
    u = (0,) + tuple(range(2*(n-1), 3, -2)) + (0,)
    P = (1,) + (0,)*(n-2) + (1,)
    E = eye(n)
    reverse = tuple(scale(-1, z) for z in E[:-1]) + (E[-1],)
    return multiply(transvection(P, u, 1), reverse)


class Tree:
    """Canonical vertices have decreasing, nonnegative legs and t>0.

    mode='positive' or 'shift' gives strictly positive vertices.
    mode='closed' includes zero legs. order='ordered' attaches all other
    permutations as leaves. order='signed' also allows either sign of time.
    """
    def __init__(self, n, mode="positive", order="canonical"):
        if type(n) is not int or n < 3:
            raise ValueError("n counts all entries and must be at least three")
        if mode not in ("positive", "closed", "shift"):
            raise ValueError("unknown mode")
        if order not in ("canonical", "ordered", "signed"):
            raise ValueError("unknown order")
        self.n, self.mode, self.order = n, mode, order
        self.positive = mode == "positive"
        (self.matrices, self.ends, self.stats, root,
         self.links, self.reps) = prepare(n, self.positive)
        self.I = eye(n)
        self.F = injection(n) if mode == "shift" else self.I
        self.back = adjoint(self.F)
        self.root = self.forward(root)[0]

    def _validate(self, v):
        if len(v) != self.n or not valid(canonical(v)):
            raise ValueError("wrong length or not a primitive Pythagorean tuple")
        if self.mode != "closed" and 0 in v:
            raise ValueError("zero legs excluded in this mode")
        if self.order == "canonical" and canonical(v) != v:
            raise ValueError("use decreasing legs or choose --order ordered")
        if self.order == "ordered" and any(z < 0 for z in v):
            raise ValueError("negative entries require --order signed")

    def _chain(self, v):
        """Is v in the union of F^j(zero face) for j>=0?"""
        while v[-2]:
            u = apply(self.back, v)
            if u != canonical(u):
                return False
            if u[-1] >= v[-1]:
                raise ArithmeticError("invalid inverse step")
            v = u
        return True

    def forward(self, v):
        if self.mode == "shift" and self._chain(v):
            return apply(self.F, v), self.F
        return v, self.I

    def backward(self, v):
        if self.mode == "shift" and self._chain(v):
            return apply(self.back, v), self.back
        return v, self.I

    def reduction(self, v):
        for i, A in enumerate(self.matrices):
            if dot(A[-1], v) < v[-1]:
                u = apply(A, v)
                if not self.positive or 0 not in u:
                    return i, u
        return None

    def parent(self, v):
        """Return (parent, integer matrix from parent to v) or None at root."""
        v = tuple(v)
        self._validate(v)
        w = canonical(v)
        if v != w:
            return w, adjoint(normalize_matrix(v))
        x, inverse_shift = self.backward(w)
        step = self.reduction(x)
        if step is not None:
            i, u = step
            p = canonical(u)
            M = adjoint(multiply(normalize_matrix(u), self.matrices[i]))
        elif x in self.links:
            p, M = self.links[x]
        elif v == self.root:
            return None
        else:
            raise ArithmeticError("unaccounted terminal")
        parent, forward_shift = self.forward(p)
        if self.mode == "shift":
            M = multiply(adjoint(inverse_shift), multiply(M, adjoint(forward_shift)))
        return parent, M

    def children(self, v):
        """Yield children exactly once. The method uses no visited table."""
        v = tuple(v)
        self._validate(v)
        if canonical(v) != v:
            return
        if self.order != "canonical":
            signed = self.order == "signed"
            for legs in arrangements(v[:-1], signed):
                for time in ((v[-1], -v[-1]) if signed else (v[-1],)):
                    if legs+(time,) != v:
                        yield legs+(time,)
        p, _ = self.backward(v)
        for child, (parent, _) in self.links.items():
            if parent == p:
                yield self.forward(child)[0]
        for i, A in enumerate(self.matrices):
            for x in potential_children(p, adjoint(A), self.positive):
                step = self.reduction(x)
                if step is not None and step[0] == i:
                    yield self.forward(x)[0]

    def path(self, v):
        """Return the path from the root, as a list of tuples."""
        path = [tuple(v)]
        while (edge := self.parent(path[-1])) is not None:
            path.append(edge[0])
        return path[::-1]

    def data(self):
        return dict(n=self.n, mode=self.mode, order=self.order, root=self.root,
                    reduction_matrices=self.matrices, terminals=self.ends,
                    orbit_representatives=self.reps, cells=self.stats,
                    terminal_links=[dict(child=z, parent=x, forward_matrix=m,
                                         multiplier=factor(m))
                                    for z, (x, m) in self.links.items()],
                    injection=self.F if self.mode == "shift" else None)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mode", choices=("positive", "closed", "shift"), default="positive")
    parser.add_argument("--order", choices=("canonical", "ordered", "signed"), default="canonical")
    parser.add_argument("action", choices=("path", "parent", "children", "data", "root"))
    parser.add_argument("values", type=int, nargs="+",
                        help="n for data/root, tuple entries in all other cases")
    args = parser.parse_args()
    v = tuple(args.values)
    by_size = args.action in ("data", "root")
    if by_size and len(v) != 1:
        parser.error("supply a single n")
    try:
        tree = Tree(v[0] if by_size else len(v), args.mode, args.order)
        if args.action == "root":
            result = tree.root
        elif args.action == "data":
            result = tree.data()
        elif args.action == "children":
            for child in tree.children(v):
                print(*child)
            return
        elif args.action == "path":
            for node in tree.path(v):
                print(*node)
            return
        else:
            e = tree.parent(v)
            result = None if e is None else dict(parent=e[0], forward_matrix=e[1],
                                                  multiplier=factor(e[1]))
        print(json.dumps(result, indent=2))
    except ValueError as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
