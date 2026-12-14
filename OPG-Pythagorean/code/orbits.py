"""Integral null rays, their positive definite quotients and optimal links.

All searches are finite. The lattice routines use exact rational arithmetic.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt

from lorentz import (apply, dot, dual, eye, factor, norm, pair, plus, scale,
                     transpose, valid)


def characteristic(r):
    return all(x % 2 for x in r)


def extended(a, b):
    """g >= 0 and s, t with sa+tb=g."""
    x, y, u, v = 1, 0, 0, 1
    while b:
        q = a//b
        a, b, x, u, y, v = b, a-q*b, u, x-q*u, v, y-q*v
    return (a, x, y) if a >= 0 else (-a, -x, -y)


def split(row, basis):
    """Unimodularly change basis so the gcd is in the first position."""
    data = [(dot(row, z), z) for z in basis]
    data.sort(key=lambda p: (not p[0], abs(p[0])))
    a, w = data[0]
    if a < 0:
        a, w = -a, scale(-1, w)
    kernel = []
    for b, z in data[1:]:
        if not b:
            kernel.append(z)
            continue
        g, s, t = extended(a, b)
        kernel.append(plus(scale(a//g, z), w, -(b//g)))
        w, a = plus(scale(s, w), z, t), g
    if a != 1:
        raise ValueError("expected a primitive functional")
    return w, tuple(kernel)


@lru_cache(maxsize=512)
def partner(r):
    """An integral w with (r,w)=-1 and Q(w)=0 (ordinary) or 1 (characteristic)."""
    if not valid(r):
        raise ValueError("expected a primitive future null vector")
    unit = eye(len(r))
    for i, a in enumerate(r[:-1]):
        if r[-1] - abs(a) == 1:
            return plus(unit[-1], unit[i], 1 if a > 0 else -1)
    z, _ = split(dual(r), unit)
    w = scale(-1, z)
    kappa = int(characteristic(r))
    if (norm(w)-kappa) % 2:
        e = next(e for e in unit if pair(r, e) % 2 == 0)
        perp = plus(e, w, pair(r, e))
        w = plus(w, perp)
    w = plus(w, r, (norm(w)-kappa)//2)
    if pair(w, r) != -1 or norm(w) != kappa:
        raise ArithmeticError("invalid partner")
    return w


def bridge(r, v):
    """An integer similitude taking a primitive r exactly to v.

    It exists unless r is characteristic and v ordinary. The sign adjustment
    in the odd case ensures that D is odd. Doubled coefficients avoid floats.
    """
    if len(r) != len(v) or not valid(r) or not valid(v):
        raise ValueError("expected two primitive future null vectors")
    if r == v:
        return eye(len(r))
    w = partner(r)
    kappa = norm(w)
    change_sign = False
    if kappa:
        if not characteristic(v):
            raise ValueError("an integral similitude cannot leave the characteristic class")
        change_sign = pair(r, v) % 4 == 0

    def sign(x):
        return (-x[0],) + x[1:] if change_sign else x

    diff = plus(sign(r), v, -1)
    m = -pair(sign(r), v)
    D = m//(1+kappa)

    def H(x):
        # D times the reflection sending sign(r) to v, after the sign change.
        z = sign(x)
        return plus(scale(D, z), diff, -(pair(diff, z)//(1+kappa)))

    twice_hw0 = plus(scale(2, H(w)), v, D*kappa)

    def image(x):
        b = -pair(r, x)
        twice_a = -2*pair(w, x) + kappa*b
        y = plus(scale(2, H(x)), v, (1-D)*twice_a)
        y = plus(y, twice_hw0, (D-1)*b)
        if any(t % 2 for t in y):
            raise ArithmeticError("nonintegral link")
        return tuple(t//2 for t in y)

    M = transpose(tuple(image(e) for e in eye(len(r))))
    if factor(M) != D*D or apply(M, r) != v:
        raise ArithmeticError("bad link")
    return M


def gram(basis):
    return tuple(tuple(pair(x, y) for y in basis) for x in basis)


def ldl(G):
    """Return L and diag(D) in a positive definite factorization G=L D L^t."""
    L, D = [], []
    for i, row in enumerate(G):
        z = []
        for j in range(i):
            a = row[j] - sum(z[k]*L[j][k]*D[k] for k in range(j))
            z.append(F(a)/D[j])
        b = row[i] - sum(z[k]**2 * D[k] for k in range(i))
        if b <= 0:
            raise ArithmeticError("indefinite complement")
        D.append(F(b))
        L.append(z+[F(1)])
    return L, D


def reduce_basis(basis):
    """Exact LLL reduction with delta=3/4, for enumeration speed only."""
    b = list(basis)
    k = 1
    L, D = ldl(gram(b))
    while k < len(b):
        for j in reversed(range(k)):
            m = round(L[k][j])
            if m:
                b[k] = plus(b[k], b[j], -m)
                for i in range(j+1):
                    L[k][i] -= m*L[j][i]
        if D[k] >= (F(3, 4)-L[k][k-1]**2)*D[k-1]:
            k += 1
        else:
            b[k-1], b[k] = b[k], b[k-1]
            L, D = ldl(gram(b))
            k = max(1, k-1)
    return tuple(sorted(b, key=norm))


@lru_cache(maxsize=512)
def complement(v):
    w = partner(v)
    _, perp = split(dual(v), eye(len(v)))
    _, basis = split(dual(w), perp)
    return reduce_basis(basis)


def combinations_of_norm(basis, target, origin=None):
    """Enumerate a norm shell by completing squares from last to first."""
    L, D = ldl(gram(basis))
    n = len(basis)
    if origin is None:
        origin = (0,)*len(basis[0])
    offsets = []
    for i, b in enumerate(basis):
        correction = sum(L[i][j]*D[j]*offsets[j] for j in range(i))
        offsets.append((pair(origin, b)-correction)/D[i])
    residual = norm(origin)-sum(D[i]*offsets[i]**2 for i in range(n))
    if residual > target:
        return
    coeffs = [0]*n
    cols = transpose(basis)

    def visit(i, budget):
        if i < 0:
            if not budget:
                yield plus(origin, tuple(dot(x, coeffs) for x in cols))
            return
        offset = sum((L[j][i]*coeffs[j] for j in range(i+1, n)), offsets[i])
        a, b = offset.numerator, offset.denominator
        bound = b*b*budget / D[i]
        radius = isqrt(bound.numerator//bound.denominator)
        for z in range(-((radius+a)//b), (radius-a)//b+1):
            coeffs[i] = z
            yield from visit(i-1, budget-D[i]*(z+offset)**2)

    yield from visit(n-1, F(target)-residual)


@lru_cache(maxsize=1024)
def shell(v, target):
    return tuple(combinations_of_norm(complement(v), target))


def inverse(A):
    n = len(A)
    rows = [list(map(F, r+e)) for r, e in zip(A, eye(n))]
    for i in range(n):
        j = next(j for j in range(i, n) if rows[j][i])
        rows[i], rows[j] = rows[j], rows[i]
        rows[i] = [x/rows[i][i] for x in rows[i]]
        for j in range(n):
            if j != i and rows[j][i]:
                rows[j] = [x-rows[j][i]*y for x, y in zip(rows[j], rows[i])]
    if any(x.denominator != 1 for row in rows for x in row[n:]):
        raise ArithmeticError("basis was not unimodular")
    return tuple(tuple(int(x) for x in r[n:]) for r in rows)


@lru_cache(maxsize=512)
def components(v):
    """Sizes of the nonorthogonality components of the norm-two vectors."""
    remaining = set(shell(v, 2))
    sizes = []
    while remaining:
        todo = [remaining.pop()]
        count = 0
        while todo:
            a = todo.pop()
            count += 1
            more = [b for b in remaining if pair(a, b)]
            remaining.difference_update(more)
            todo.extend(more)
        sizes.append(count)
    return tuple(sorted(sizes))


def match(r, v):
    """A basis of K(v) with the Gram matrix of our basis of K(r), if any."""
    if len(shell(r, 1)) != len(shell(v, 1)):
        return None
    if len(r) >= 18 and components(r) != components(v):
        return None
    source = complement(r)
    G = gram(source)
    zero = (0,)*len(v)
    # In a reflection orbit it is enough to try a lexicographically
    # minimal extension. A root orthogonal to prior choices fixes them.
    roots = tuple(w for w in shell(v, 1)+shell(v, 2) if w > zero)

    def search(images, free, origins, active):
        i = len(images)
        for z in combinations_of_norm(free, G[i][i], origins[0]):
            if any(pair(z, w) > 0 for w in active):
                continue
            try:
                pivot, rest = split(dual(z), free)
            except ValueError:
                # An extendible partial basis pairs surjectively with Z^i
                # by unimodularity. Hence the last functional must be primitive.
                continue
            if i+1 == len(source):
                return images+(z,)
            updated = [plus(w, pivot, G[j][i]-pair(z, w))
                       for j, w in enumerate(origins[1:], i+1)]
            remain = tuple(w for w in active if pair(z, w) == 0)
            result = search(images+(z,), reduce_basis(rest), updated, remain)
            if result is not None:
                return result
        return None

    return search((), complement(v), [zero]*len(source), roots)


def isometry(r, v):
    """Return a unimodular isometry r -> v, or None for different orbits."""
    if len(r) != len(v) or characteristic(r) != characteristic(v):
        return None
    if r == v:
        return eye(len(r))
    images = match(r, v)
    if images is None:
        return None
    source = (r, partner(r)) + complement(r)
    target = (v, partner(v)) + images
    # If S,T have basis vectors as rows, A = (S^{-1} T)^t.
    At = tuple(apply(transpose(target), row) for row in inverse(source))
    A = transpose(At)
    if factor(A) != 1 or apply(A, r) != v:
        raise ArithmeticError("bad isometry")
    return A


def connect(ends):
    """Group terminals by orbit and attach each other orbit exactly once.

    Returns the root, incoming links indexed by child, and representatives.
    """
    links, reps = {}, []
    for v in sorted(ends, key=lambda z: (z[-1], z)):
        for r in reps:
            A = isometry(r, v)
            if A is not None:
                links[v] = r, A
                break
        else:
            reps.append(v)
    root = next(r for r in reps if not characteristic(r))
    first_char = next((r for r in reps if characteristic(r)), None)
    for v in reps:
        if v != root:
            r = first_char if characteristic(v) and v != first_char else root
            links[v] = r, bridge(r, v)
    return root, links, tuple(reps)
