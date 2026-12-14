"""A terminating, rational polytope search for a finite descent list.

A vertex (x,t) represents x/t with gcd(x,t)=1, t>0. A cell is a dict
from vertices to bit masks of tight defining inequalities. No numerical
tolerances, linear-programming libraries or precomputed cutoffs are used.
"""
from math import gcd, isqrt

from lorentz import candidates, complete, dot, eye, norm, pair, plus, primitive, shapes


def simplex(d):
    mask = (1 << (d+1))-1
    return {(1,)*j+(0,)*(d-j)+(1,): mask ^ (1 << j) for j in range(d+1)}


def section(cell, form, bit, equality=False):
    """Clip by form >= 0 (or = 0), retaining exact vertices and incidences."""
    signs = {v: dot(form, v) for v in cell}
    keep = {v: m | bit for v, m in cell.items() if not signs[v]}
    pos = [v for v in cell if signs[v] > 0]
    neg = [v for v in cell if signs[v] < 0]
    if not equality:
        keep.update((v, cell[v]) for v in pos)
    if not pos or not neg:
        return keep
    dimension = len(form)-1
    owners = {}
    for i, mask in enumerate(cell.values()):
        while mask:
            flag = mask & -mask
            owners[flag] = owners.get(flag, 0) | (1 << i)
            mask ^= flag
    all_vertices = (1 << len(cell))-1
    for p in pos:
        for q in neg:
            common = cell[p] & cell[q]
            # The smallest common face has precisely two vertices iff pq
            # is an edge. This also applies to a lower-dimensional cell.
            if common.bit_count() < dimension-1:
                continue
            face, mask = all_vertices, common
            while mask:
                flag = mask & -mask
                face &= owners[flag]
                mask ^= flag
            if face.bit_count() != 2:
                continue
            v = primitive(tuple(signs[p]*b-signs[q]*a for a, b in zip(p, q)))
            keep[v] = common | bit
    return keep


def relevant(cell, row):
    """Could row vanish at a point with positive smallest coordinate?

    The sign test is conservative. A zero restricted to x_d=0 is irrelevant
    to the strictly positive problem.
    """
    signs = {v: dot(row, v) for v in cell}
    return ((min(signs.values()) < 0 < max(signs.values())) or
            any(v[-2] and not q for v, q in signs.items()))


def usable(a, v, cell, positive):
    return (dot(a[-1], v) < v[-1] and
            (not positive or all(any(dot(row, z) for z in cell) for row in a[:-1])))


def failures(a, cell, positive, bit):
    """Cover the failure set by smaller rational polytopes."""
    cut = plus(a[-1], eye(len(a))[-1], -1)
    yield section(cell, cut, bit)
    if positive:
        for row in a[:-1]:
            if relevant(cell, row):
                yield section(cell, row, bit, equality=True)


def short_cell(cell):
    """Return all rational unit directions on a point or closed segment."""
    ends = [v for v in cell if not norm(v)]
    if len(cell) == 2:
        p, q = cell
        a, b, c = norm(p), pair(p, q), norm(q)
        # Solve Q(z p + q)=0 with z strictly positive.
        disc = b*b-a*c
        if not a:
            ratios = [(-c, 2*b)]
        elif disc >= 0 and isqrt(disc)**2 == disc:
            ratios = [(-b + sign*isqrt(disc), a) for sign in (-1, 1)]
        else:
            ratios = []
        for top, bot in ratios:
            if top*bot > 0:
                ends.append(primitive(tuple(abs(top)*x+abs(bot)*y for x, y in zip(p, q))))
    return ends


# A few previously found time rows speed up larger examples. They carry
# no trusted conclusions. Each is completed to an isometry and tested again.
# With rows=() the general search still terminates.
HINTS = (
    (2, (1,)*3),
    (10, (3,)*11),
    (15, (4,)*14),
    (17, (4,)*18),
    (17, (8,) + (4,)*14),
    (23, (9,)*2 + (5,)*14 + (4,)),
    (31, (10,)*6 + (6,)*10),
    (33, (10,)*8 + (6,)*8),
    (48, (21,) + (14,)*7 + (7,)*10),
    (61, (19,)*8 + (16,) + (8,)*9),
    (37, (12,)*7 + (6,)*10),
    (35, (12,)*5 + (6,)*14),
    (48, (14,)*10 + (7,)*7),
    (55, (20,)*4 + (14,)*4 + (8,)*10),
    (50, (21,) + (14,)*8 + (7,)*10),
)


def hinted(v, rows):
    d = len(v)-1
    for h, prefix in rows:
        if len(prefix) <= d:
            a = prefix + (0,)*(d-len(prefix))
            if dot(a, v[:-1]) > (h-1)*v[-1]:
                matrix = complete(a, h)
                if matrix is not None:
                    return matrix
    return None


def reflection(v):
    """Try small integral reflections before the exhaustive search."""
    d = len(v)-1
    for b in range(1, 45):
        for k in (2, 1):
            # A normal (w,b) of norm k yields I-2(w,b)(w,-b)^t/k.
            for w in shapes(d, b*b+k, b, v[:-1], b*v[-1]):
                h = 1+2*b*b//k
                row = tuple(2*b//k*x for x in w)
                return complete(row, h)
    return None


def build(d, positive=True, audit=None, rows=HINTS):
    """Return the matrices, terminal vectors and statistics for d legs.

    The optional callback receives every interior search step. A finite tree
    of cuts exists by the compactness argument in the accompanying paper.
    A successful run is also a directly checkable proof for this d.
    """
    if type(d) is not int or d < 2:
        raise ValueError("at least two legs required")
    todo = [(simplex(d), 1 << (d+1))]
    seen, matrices, vertices = set(), {}, set()
    steps = 0
    while todo:
        cell, bit = todo.pop()
        if not cell or (positive and not any(v[-2] for v in cell)):
            continue
        key = frozenset(cell)
        if key in seen:
            continue
        seen.add(key)
        if len(cell) <= 2:
            vertices.update(z for z in short_cell(cell) if z[-2] or not positive)
            continue
        if all(norm(z) >= 0 for z in cell) and all(
                pair(z, w) >= 0 for z in cell for w in cell):
            vertices.update(z for z in cell if not norm(z) and (z[-2] or not positive))
            continue
        v = next((z for z in cell if norm(z) > 0), None)
        if v is None:
            # The closed unit ball is strictly convex. All remaining
            # unit directions must be individual vertices.
            vertices.update(z for z in cell if not norm(z) and (z[-2] or not positive))
            continue
        a = None
        if not positive and d >= 16:
            if d < 18:
                a = hinted(v, rows)
            else:
                a = hinted(v, rows[:3]) or reflection(v)
        if a is None:
            a = next(g for g in candidates(v) if usable(g, v, cell, positive))
        matrices.setdefault(a, len(matrices))
        steps += 1
        if audit is not None:
            audit(steps, cell, v, a)
        todo.extend((part, bit << 1) for part in failures(a, cell, positive, bit))

    def terminal(v):
        return not any(dot(a[-1], v) < v[-1] and
                       (not positive or all(dot(r, v) for r in a[:-1])) for a in matrices)

    roots = sorted(filter(terminal, vertices), key=lambda x: (x[-1], x))
    # Further valid rows may shrink the terminal set. The earlier proof
    # already covers every point outside it.
    if not positive and d >= 18:
        for h, prefix in rows[3:]:
            if len(prefix) <= d:
                a = complete(prefix + (0,)*(d-len(prefix)), h)
                if a is not None:
                    keep = [x for x in roots if dot(a[-1], x) >= x[-1]]
                    if len(keep) != len(roots):
                        roots = keep
                        matrices.setdefault(a, len(matrices))
    if not roots or not all(gcd(*v) == 1 for v in roots):
        raise ArithmeticError("missing or invalid terminal")
    return tuple(matrices), tuple(roots), dict(cells=len(seen), cuts=steps, ends=len(vertices))
