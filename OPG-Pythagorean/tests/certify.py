"""Check the JSONL certificates from scratch without importing the generator.

Integer rays are intersected with homogeneous half-spaces. This verifier
uses ranks of active constraint rows for adjacency and the discriminant
on two-generator cones. Its only empirical comparison is the final count
of quotient classes against the public sequence A005134.
"""
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
# OEIS A005134, dimensions 0 through 18, entry checked on 2026-12-14.
COUNTS = (1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 4, 5, 8, 9, 13)


def check(p, msg):
    if not p:
        raise ArithmeticError(msg)


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def B(x, y):
    return dot(x, y)-2*x[-1]*y[-1]


def image(A, x):
    return tuple(dot(a, x) for a in A)


def verify_matrix(A, n, c):
    check(type(c) is int and c > 0 and len(A) == n and all(
        len(a) == n and all(type(z) is int for z in a) for a in A), "matrix shape")
    cols = list(zip(*A))
    for i, x in enumerate(cols):
        check(B(x, x) == (c if i < n-1 else -c), ("norm", x, c))
        check(all(B(x, y) == 0 for y in cols[:i]), "not orthogonal")


def clean(v):
    divisor = gcd(*v)
    return tuple(x//divisor for x in v)


def add(x, s, y, t):
    return clean(tuple(s*a+t*b for a, b in zip(x, y)))


def section(rays, rows, normal, equality):
    """Retain the indicated side and all boundary intersections on edges."""
    n = len(normal)
    signs = [(v, dot(v, normal)) for v in rays]
    pos = [(v, a) for v, a in signs if a > 0]
    neg = [(v, a) for v, a in signs if a < 0]
    result = {v for v, a in signs if a == 0 or (a > 0 and not equality)}
    if pos and neg:
        active = {v: sum(1 << i for i, c in enumerate(rows) if not dot(v, c))
                  for v, a in signs if a}

        @lru_cache(maxsize=100000)
        def edge(mask):
            # The smallest common face is a two-dimensional cone exactly
            # when the active rows have rank n-2. Integer elimination.
            basis = {}
            while mask:
                j = (mask & -mask).bit_length()-1
                mask ^= 1 << j
                z = rows[j]
                for k, a in basis.items():
                    if z[k]:
                        z = tuple(a[k]*v-z[k]*w for v, w in zip(z, a))
                if any(z):
                    basis[next(i for i, v in enumerate(z) if v)] = clean(z)
                    if len(basis) == n-2:
                        return True
            return False

        for x, a in neg:
            mx = active[x]
            for y, b in pos:
                shared = mx & active[y]
                if shared.bit_count() >= n-2 and edge(shared):
                    result.add(add(x, b, y, -a))
    return frozenset(result), rows+(normal,)


def boundary(rays):
    """Intersection with Q=0 when the section is one-dimensional or smaller."""
    result = {x for x in rays if B(x, x) == 0}
    if len(rays) == 2:
        u, v = rays
        a, b, c = B(u, u), B(u, v), B(v, v)
        if not a:
            u, v, a, c = v, u, c, a
        disc = b*b-a*c
        if a and disc >= 0 and isqrt(disc)**2 == disc:
            for z in {-b-isqrt(disc), -b+isqrt(disc)}:
                if z*a > 0:
                    result.add(add(u, abs(z), v, abs(a)))
    return result


def check_cover(n, positive, matrices):
    normals = tuple(tuple(int(j == i)-int(j == i+1) for j in range(n))
                    for i in range(n-2))
    normals += ((0,)*(n-2)+(1, 0), (-1,)+(0,)*(n-2)+(1,))
    simplex = frozenset((1,)*i+(0,)*(n-i-1)+(1,) for i in range(n))
    todo = [(simplex, normals)]
    seen, ends = set(), set()
    while todo:
        rays, rows = todo.pop()
        if not rays or rays in seen or (positive and all(x[-2] == 0 for x in rays)):
            continue
        seen.add(rays)
        if len(rays) <= 2:
            ends.update(boundary(rays))
            continue
        exterior = [x for x in rays if B(x, x) > 0]
        if not exterior or (all(B(x, x) >= 0 for x in rays)
                            and all(B(x, y) >= 0 for x, y in combinations(rays, 2))):
            ends.update(x for x in rays if not B(x, x))
            continue
        for A in matrices:
            if not any(dot(A[-1], v) < v[-1] for v in exterior):
                continue
            if positive and any(not any(dot(a, x) for x in rays) for a in A[:-1]):
                continue
            u = A[-1]
            todo.append(section(rays, rows, u[:-1]+(u[-1]-1,), False))
            if positive:
                for a in A[:-1]:
                    todo.append(section(rays, rows, a, True))
            break
        else:
            raise ArithmeticError(("unresolved cell", n, len(rays), exterior[0]))

    def terminal(x):
        for A in matrices:
            y = image(A, x)
            if y[-1] < x[-1] and (not positive or all(y)):
                return False
        return True

    return {x for x in ends if (not positive or x[-2]) and terminal(x)}


def verify(e):
    n, positive = e["n"], e["mode"] == "positive"
    matrices = [tuple(map(tuple, A)) for A in e["reduction_matrices"]]
    for A in matrices:
        verify_matrix(A, n, 1)
        check(A[-1][-1] > 0, "time reversal")
    ends = set(map(tuple, e["terminals"]))
    for x in ends:
        check(len(x) == n and x[-1] > 0 and x[-2] >= int(positive) and
              all(x[i] >= x[i+1] for i in range(n-2)) and not B(x, x) and
              gcd(*x) == 1, ("invalid terminal", x))
    root = tuple(e["root"])
    check(root in ends and check_cover(n, positive, matrices) == ends,
          ("incomplete cover", n, positive))
    links = {}
    bridges = 0
    for link in e["terminal_links"]:
        p, v = tuple(link["parent"]), tuple(link["child"])
        A, c = link["forward_matrix"], link["multiplier"]
        verify_matrix(A, n, c)
        check(image(A, p) == v and p in ends and v not in links, "invalid link")
        links[v] = p
        bridges += c > 1
    check(set(links) == ends-{root}, "missing link")
    for x in ends:
        for _ in range(len(ends)):
            if x == root:
                break
            x = links[x]
        else:
            raise ArithmeticError("terminal cycle")
    check(bridges+1 == len(e["orbit_representatives"]) == COUNTS[n-2],
          ("comparison with A005134", n))


def main():
    path = ROOT / "results/catalog.jsonl"
    entries = [json.loads(line) for line in path.read_text().splitlines()]
    check([(e["mode"], e["n"]) for e in entries] ==
          [(m, n) for m, bound in (("positive", 10), ("closed", 20))
           for n in range(3, bound+1)], "catalog order")
    for e in entries:
        if len(sys.argv) > 1 and e["n"] > int(sys.argv[1]):
            continue
        verify(e)
        print("PASS", e["mode"], e["n"], flush=True)


if __name__ == "__main__":
    main()
