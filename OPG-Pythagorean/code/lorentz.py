"""Exact integer linear algebra for the form x_1^2 + ... + x_d^2 - t^2.

Vectors are tuples, time last. A matrix acts on a column from the left.
"""
from functools import lru_cache
from math import gcd, isqrt


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def pair(a, b):
    return dot(a, b) - 2*a[-1]*b[-1]


def norm(v):
    return pair(v, v)


def dual(v):
    return v[:-1] + (-v[-1],)


def scale(k, v):
    return tuple(k*x for x in v)


def plus(a, b, k=1):
    """a + k b"""
    return tuple(x+k*y for x, y in zip(a, b, strict=True))


def primitive(v):
    g = gcd(*v)
    return tuple(x//g for x in v)


def valid(v):
    return (len(v) >= 3 and v[-1] > 0 and all(type(x) is int for x in v)
            and norm(v) == 0 and gcd(*v) == 1)


def canonical(v):
    return tuple(sorted(map(abs, v[:-1]), reverse=True)) + (abs(v[-1]),)


@lru_cache(maxsize=64)
def eye(n):
    return tuple(tuple(int(i == j) for j in range(n)) for i in range(n))


def transpose(a):
    return tuple(zip(*a, strict=True))


def apply(a, v):
    return tuple(dot(row, v) for row in a)


def multiply(a, b):
    return tuple(apply(transpose(b), row) for row in a)


def adjoint(a):
    """J A^t J. For an isometry this is the inverse."""
    rows = tuple(dual(col) for col in transpose(a))
    return rows[:-1] + (scale(-1, rows[-1]),)


def factor(a):
    """Return the positive multiplier c of A^t J A = cJ, checking the identity."""
    n = len(a)
    if any(len(row) != n or any(type(x) is not int for x in row) for row in a):
        raise ValueError("expected a square integer matrix")
    c = -norm(a[-1])
    if c <= 0 or multiply(adjoint(a), a) != tuple(scale(c, e) for e in eye(n)):
        raise ValueError("matrix does not have a positive multiplier")
    return c


def normalize_matrix(v):
    """A signed permutation taking a nonzero-time v to canonical(v)."""
    unit = eye(len(v))
    order = sorted(range(len(v)-1), key=lambda i: -abs(v[i]))
    return tuple(scale(1 if v[i] >= 0 else -1, unit[i]) for i in order) + (scale(1 if v[-1] > 0 else -1, unit[-1]),)


def transvection(p, u, k):
    """T_{p,k u}; assumes p null, u perpendicular and of even norm."""
    if norm(p) or pair(p, u) or norm(u) % 2:
        raise ValueError("bad transvection data")

    def image(x):
        alpha = -pair(p, x)
        return plus(plus(x, u, k*alpha), p, k*pair(u, x) + k*k*alpha*(norm(u)//2))
    return transpose(tuple(image(x) for x in eye(len(p))))


def shapes(d, s, limit, y, need):
    """Decreasing (weak) nonnegative d-vectors of squared norm s."""
    if need >= 0 and need*need >= s*dot(y, y):
        return
    if s == 0:
        yield (0,)*d
        return
    if d == 0:
        return
    for j in range(min(limit, isqrt(s)), 0, -1):
        if d*j*j < s:
            break
        for tail in shapes(d-1, s-j*j, j, y[1:], need-j*y[0]):
            yield (j,) + tail


@lru_cache(maxsize=4096)
def complete(a, h):
    """Complete the time row (-a,h), for sorted a>=0 with |a|^2=h^2-1.

    Its integral perpendicular is positive definite. The distinct unoriented
    vectors of norm one in it are orthogonal. For a row (u,-b), b>0,
    |u - ba/h|^2 = 1 - b^2/h^2 < 1. Only floors and ceilings are needed.
    """
    d = len(a)
    if sum(x*x for x in a) != h*h-1 or h < 1:
        raise ValueError("wrong time row")
    rows = [e for e, x in zip(eye(d+1)[:-1], a) if x == 0]
    # If an integral completion exists, the nonzero values b square
    # to a total of h^2-1, with exactly r such rows by orthogonality.
    r = d-len(rows)
    cap = isqrt((h*h-1)//r) if r else 0
    for b in range(1, h):
        if b > cap and len(rows) == d-r:
            return None
        if sum(min((b*x) % h, (-b*x) % h)**2 for x in a) > h*h-b*b:
            continue
        h2 = h*h
        bounds = []
        for ai in a:
            lo, rem = divmod(b*ai, h)
            bounds.append(((lo, rem*rem), (lo+1, (h-rem)**2)) if rem else ((lo, 0),))

        def visit(i, left, u):
            if i == d:
                if left == 0 and dot(u, a) == b*h:
                    rows.append(u + (-b,))
                return
            for z, cost in bounds[i]:
                if cost <= left:
                    visit(i+1, left-cost, u+(z,))
        visit(0, h2-b*b, ())
        if len(rows) == d:
            break
    if len(rows) != d:
        return None
    return tuple(rows) + (scale(-1, a)+(h,),)


def arrangements(a, y, need):
    """Distinct signed permutations w of sorted a with w.y > need.

    y is nonnegative decreasing. The rearrangement bound discards tails
    without changing the search order.
    """
    if dot(a, y) <= need:
        return
    if not a or not a[0]:
        yield a
        return
    for sign in (1, -1):
        for i, x in enumerate(a):
            if (i and a[i-1] == x) or (sign == -1 and not x):
                continue
            for rest in arrangements(a[:i]+a[i+1:], y[1:], need-sign*x*y[0]):
                yield (sign*x,) + rest


def orient(a, w, base):
    """Transfer the column signs and order of a to w."""
    remaining = list(range(len(a)))
    idx = []
    for x in w:
        j = next(i for i in remaining if a[i] == abs(x))
        remaining.remove(j)
        idx.append((j, 1 if x >= 0 else -1))
    return tuple(tuple(row[j]*s for j, s in idx)+(row[-1],) for row in base)


def candidates(v):
    """All decreasing integral future isometries, up to output signs/order.

    Heights increase. For any fixed bound this enumeration has finite cost.
    The input is a sorted homogeneous point of the simplex, possibly outside
    the unit sphere. Consumers stop at the first usable isometry.
    """
    d = len(v)-1
    h = 2
    while True:
        need = (h-1)*v[-1]
        for a in shapes(d, h*h-1, h-1, v[:-1], need):
            base = complete(a, h)
            if base is not None:
                for w in arrangements(a, v[:-1], need):
                    yield orient(a, w, base)
        h += 1
