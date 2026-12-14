"""Independent enumeration and local checks. No third-party packages."""
import argparse
from collections import Counter
from functools import lru_cache
from itertools import permutations, product
from math import factorial, gcd, isqrt, prod
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "code"))
from tree import Tree  # noqa: E402
from lorentz import (apply, factor, eye, adjoint, multiply, norm,
                     transvection, canonical, pair, complete, shapes)  # noqa: E402
from orbits import bridge, characteristic, isometry, partner  # noqa: E402


def check(ok, note):
    if not ok:
        raise AssertionError(note)


def direct(d, t, positive):
    """Solve the square-sum equation directly, without transformations."""
    def parts(k, total, limit):
        if k == 1:
            a = isqrt(total)
            if a*a == total and int(positive) <= a <= limit:
                yield (a,)
            return
        for a in range(isqrt((total+k-1)//k), min(limit, isqrt(total))+1):
            if a >= int(positive):
                for suffix in parts(k-1, total-a*a, a):
                    yield (a,)+suffix

    for legs in parts(d, t*t, t):
        if gcd(t, *legs) == 1:
            yield legs+(t,)


def multiplicity(legs):
    return (2**sum(bool(x) for x in legs) * factorial(len(legs)) //
            prod(factorial(z) for z in Counter(legs).values()))


def r4_limit(limit):
    """Jacobi's four-square formula, with common factors subtracted."""
    counts = [0]*(limit+1)
    for t in range(1, limit+1):
        counts[t] = 8*sum(d for d in range(1, t*t+1) if d % 4 and t*t % d == 0)
        counts[t] -= sum(counts[d] for d in range(1, t) if t % d == 0)
    return counts


@lru_cache(maxsize=65536)
def audited(M):
    return factor(M)


def edge(tree, v):
    e = tree.parent(v)
    if e is None:
        check(v == tree.root, ("second root", v))
        return None
    u, M = e
    check(audited(M) > 0 and apply(M, u) == v and u != v, (u, M, v))
    return u


def independent_five(x, positive):
    """Direct formula in Section 2, with signed triples and absolute values."""
    a, b, c, d, t = x
    for i, j, k, l in ((a, b, c, d), (a, b, d, c), (a, b, -d, c), (b, c, d, a)):
        m = i+j+k-t
        if m > 0:
            legs = tuple(sorted((abs(i-m), abs(j-m), abs(k-m), l), reverse=True))
            if not positive or legs[-1]:
                return legs+(t-m,)
    return None


def census(n, mode, limit, check_children=True):
    tree = Tree(n, mode)
    positive = mode == "positive"
    seen, children = {tree.root}, {}
    max_depth = 0
    counts = 0
    depths = {tree.root: 0}
    four = r4_limit(limit) if n == 5 and not positive else None
    for t in range(1, limit+1):
        signed = 0
        for v in direct(n-1, t, positive):
            parent = edge(tree, v)
            if n == 5:
                check(independent_five(v, positive) == parent, ("rule", v, parent))
            if parent is not None:
                children.setdefault(parent, set()).add(v)
            check(v == tree.root or v not in seen, ("repetition", v))
            seen.add(v)
            if v not in depths:
                chain = [v]
                while (u := edge(tree, chain[-1])) not in depths:
                    check(u and u not in chain, ("cycle", chain))
                    chain.append(u)
                k = depths[u]
                for z in reversed(chain):
                    k += 1
                    depths[z] = k
            max_depth = max(max_depth, depths[v])
            counts += 1
            if four:
                signed += multiplicity(v[:-1])
        if four:
            check(signed == four[t], ("four squares", t, signed, four[t]))
    check(set(depths) == seen and sum(map(len, children.values())) + 1 == counts,
          ("closure", n, mode))
    if check_children:
        # Compare whole child sets through the cutoff for a selection of parents.
        sample = sorted(seen, key=lambda v: (v[-1], v))[:max(2, 13-n)]
        for x in set(tree.ends) | set(sample):
            actual = list(tree.children(x))
            check(len(set(actual)) == len(actual), ("repeated child", x))
            for v in actual:
                check(edge(tree, v) == x, ("backward check", x, v))
            check({v for v in actual if v[-1] <= limit} == children.get(x, set()),
                  ("missing children", n, mode, x))
    return counts, max_depth


def verify_shift(n):
    raw, new = Tree(n, "closed"), Tree(n, "shift")
    check(factor(new.F) == 1, n)
    for start in raw.ends + (raw.root,):
        v = start
        for _ in range(5):
            image, _ = new.forward(v)
            check(new.backward(image)[0] == v and image[-2] > 0, ("shift", v))
            u = edge(raw, v)
            check(edge(new, image) == (None if u is None else new.forward(u)[0]), v)
            w = apply(new.F, v)
            check(w[-1] > 2*v[-1] and canonical(w) == w and w[-2] > 0, w)
            v = w
    for t in range(1, 13):
        for x in direct(n-1, t, True):
            check(new.forward(new.backward(x)[0])[0] == x, ("inverse", x))
    if n <= 9:
        lhs = {new.forward(x)[0] for x in raw.children(raw.root)}
        check(lhs == set(new.children(new.root)), "transported children")


def verify_expansion():
    for mode in ("closed", "positive", "shift"):
        for order in ("ordered", "signed"):
            for n in range(3, 6):
                tree = Tree(n, mode, order)
                x = tree.root
                choices = ((1, -1) if order == "signed" else (1,))
                expected = {tuple(c*s for c, s in zip(legs+(x[-1],), signs))
                            for legs in permutations(x[:-1])
                            for signs in product(choices, repeat=n)}
                expected.remove(x)
                all_children = list(tree.children(x))
                check(len(set(all_children)) == len(all_children), "expanded repetitions")
                actual = {z for z in all_children if canonical(z) == x}
                check(actual == expected, ("expansion", mode, order, n))
                for z in actual:
                    check(edge(tree, z) == x and not list(tree.children(z)), z)


def verify_links():
    for d in range(2, 12):
        axis = (1,)+(0,)*(d-1)+(1,)
        v = Tree(d+1, "closed").root
        check(v == axis, v)
        w = Tree(d+1, "shift").root
        M = isometry(v, w)
        check(M and apply(M, v) == w and factor(M) == 1, ("isometry", w))
        for t in range(1, 11):
            for u in direct(d, t, False):
                P = partner(u)
                check(norm(P) == int(characteristic(u)) and pair(P, u) == -1, P)
                for r in (axis, w):
                    B = bridge(r, u)
                    check(apply(B, r) == u and factor(B) >= 1, ("bridge", r, u))
    # The all-odd connector exercises both sign choices and the parity obstruction.
    for d, t in ((9, 3), (25, 5)):
        r = (1,)*d+(t,)
        v = (1,)+(0,)*(d-1)+(1,)
        dirs = (0, 2)+(0,)*(d-1)
        for k in (1, 2, 5, 14):
            target = apply(transvection(v, dirs, k), r)
            for u in (target, (-target[0],)+target[1:]):
                M = bridge(r, u)
                check(characteristic(u) and apply(M, r) == u and factor(M) > 0, u)
        try:
            bridge(r, v)
        except ValueError:
            pass
        else:
            raise AssertionError("characteristic obstruction")
    # All completions returned for small rows must pass the full matrix identity.
    for d in range(2, 11):
        for h in range(2, 12):
            for a in shapes(d, h*h-1, h-1, (0,)*d, -1):
                A = complete(a, h)
                if A:
                    check(factor(A) == 1 and multiply(A, adjoint(A)) == eye(d+1), A)
    for bad in ((2, 0, 2), (1, 1, 1), (0, 0, 0), (1, 0, 1)):
        try:
            Tree(3).parent(bad)
        except ValueError:
            continue
        raise AssertionError(("invalid input accepted", bad))


LIMITS = {3: 1200, 4: 250, 5: 100, 6: 50, 7: 32, 8: 24, 9: 20, 10: 17}


def results():
    yield ("n", "height", "positive", "max_depth_positive", "closed", "max_depth_closed")
    for n, limit in LIMITS.items():
        yield (n, limit, *census(n, "positive", limit), *census(n, "closed", limit))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--csv", action="store_true", help="write the census only")
    args = parser.parse_args()
    for row in results():
        print(",".join(map(str, row)), flush=True)
    if args.csv:
        return
    for n in range(3, 14):
        verify_shift(n)
    verify_expansion()
    verify_links()
    print("PASS census, edges, four squares, changes of coordinates, signs and connectors")


if __name__ == "__main__":
    main()
