"""Compare addresses with a direct implementation of the printed forward rules."""
import itertools
import math
import random
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(HERE / "code"))

from ppq import (EDGES, START, Block, decode, follow, locate, state,  # noqa: E402
                 _fold, _jump, _one, MASK)
from rank import D, _Scale, level_size, rank, unrank  # noqa: E402

# Independent transcription of the M rows on page 15, before exceptions.
M = {
    0:  (0, 2, 3, 4),
    2:  (0, 2, 3, 4, 34),
    3:  (0, 2, 3, 4, 24),
    4:  (0, 2, 3, 4, 23),
    23: (0, 2, 3, 4, 24, 34),
    24: (0, 2, 3, 4, 23, 34),
    34: (0, 2, 3, 4, 23, 24),
}


def children(q, incoming):
    h, x, y, z = q
    if incoming is None:
        labels = [0]
    else:
        options = set(M[incoming])
        if x == y:
            options.difference_update((3, 34))
        if not y:
            options.difference_update((3, 23, 24, 34))
        if h == x + z:
            options.add(24)
        labels = sorted(options)
    for letter in labels:
        a, b, c = [(-q[j-1] if str(j) in str(letter) else q[j-1])
                   for j in (2, 3, 4)]
        yield letter, (2*h+a+b+c, h+b+c, h+a+c, h+a+b)


def canonical(q):
    return q[0], *sorted(q[1:])


def ray(k):
    j = (k+1)//2
    if k % 2:
        return 2*j*j+1, 2*j*j, 2*j, 1
    return 2*j*(j+1)+1, 2*j*(j+1), 0, 2*j+1


def breadth(maxlevel=8):
    row = [((1, 0, 0, 1), ())]
    seen = set()
    states = set()
    index = 0
    old, largest = 1, 1
    for depth in range(maxlevel+1):
        assert len(row) == level_size(depth)
        minimum = 1+(depth+1)**2//2
        assert [q for q, _ in row if q[0] <= minimum] == [ray(depth)]
        assert [w for q, w in row if q[0] >= largest] == [(0,)*depth]
        assert max(q[0] for q, _ in row) == largest
        old, largest = largest, 4*largest-old
        nxt = []
        for q, word in row:
            key = canonical(q)
            assert key not in seen
            seen.add(key)
            s = state(q)
            states.add(s)
            edges = list(children(q, word[-1] if word else None))
            assert list(EDGES[s]) == [t for t, _ in edges]
            assert rank(word) == index and unrank(index) == word
            index += 1
            assert follow(word) == q
            for point, fast in ((q, False), ((-q[0], q[3], -q[2], q[1]), True)):
                a = locate(point, accelerated=fast)
                assert a.representative == q and a.depth == depth
                assert tuple(a.expand()) == word and decode(a.blocks) == q
            for t, child in edges:
                assert child[0] > q[0] and min(child) >= 0
                assert EDGES[s][t] == state(child)
                if depth < maxlevel:
                    nxt.append((child, word+(t,)))
        row = nxt
    assert states == set(EDGES)
    print(f"PASS p.15 rules, inverses, state transitions and ranks, levels 0..{maxlevel}: {index}")


def bounded(height=501):
    # Independent enumeration by a²+b² = h²-c², 0 <= a <= b <= c.
    pairs = {}
    for b in range(height+1):
        for a in range(b+1):
            pairs.setdefault(a*a+b*b, []).append((a, b))
    direct = set()
    for h in range(1, height+1):
        for c in range(1, h+1):
            for a, b in pairs.get(h*h-c*c, []):
                if b <= c and math.gcd(h, a, b, c) == 1:
                    direct.add((h, a, b, c))
    todo = [((1, 0, 0, 1), None)]
    found = set()
    variations = 0
    while todo:
        q, incoming = todo.pop()
        key = canonical(q)
        assert key not in found
        found.add(key)
        todo.extend((p, t) for t, p in children(q, incoming) if p[0] <= height)
        a = locate(key)
        assert a.representative == q and decode(a.blocks) == q
        assert a.depth <= math.isqrt(2*q[0]-1)-1
        if q[0] <= 51:
            for perm in itertools.permutations(q[1:]):
                for eps in itertools.product((1, -1), repeat=4):
                    args = tuple(x*y for x, y in zip(eps, (q[0], *perm)))
                    b = locate(args)
                    assert b.representative == q and tuple(b.expand()) == tuple(a.expand())
                    variations += 1
    assert found == direct
    print(f"PASS heights 1..{height}: {len(found)} classes, {variations} signed/order tests through 51")


def counts(nmax=1000):
    assert len(EDGES) == 16
    for s in D:
        assert D[s] == sum(D[t] for t in EDGES[s].values())
    f = {s: 1 for s in EDGES}
    total = 0
    scale = _Scale()
    for n in range(nmax+1):
        assert scale == _Scale.at(n)
        assert all(f[s] == scale.count(s) for s in D)
        assert level_size(n) == f[START]
        total += f[START]
        assert scale.offset() == total
        if n:
            scale.down()
            assert scale == _Scale.at(n-1)
            scale.up()
        scale.up()
        f = {s: sum(f[t] for t in edges.values()) for s, edges in EDGES.items()}
    print(f"PASS descendant formulas vs. transfer counts, all 16 states through {nmax}")


def jumps():
    for r in range(1, 18):
        for v in range(501):
            x = v
            for k in range(40):
                assert _fold(v, r, k) == x
                x = abs(r-x)
    rng = random.Random(516096)
    pairs = set()
    for _ in range(3000):
        # Generate nonnegative primitive points in the cusp with two independent
        # small coordinates, then permute and compare every upward block.
        m, a, b = rng.randint(1, 25), rng.randint(100, 1200), rng.randint(0, 900)
        w = (a*a+b*b+m*m, a*a+b*b-m*m, 2*a*m, 2*b*m)
        g = math.gcd(*w)
        q = tuple(t//g for t in w)
        answer = locate(q)
        plain = locate(q, accelerated=False)
        assert tuple(answer.expand()) == tuple(plain.expand())
        assert decode(answer.blocks) == plain.representative == answer.representative
        legs = list(q[1:])
        rng.shuffle(legs)
        p = (q[0], *legs)
        end, runs, _ = _jump(p)
        for pat, times in runs:
            if len(pat) == 2:
                pairs.add(pat)
                pairs.add(pat[::-1])  # the forward block
            for _ in range(times):
                for t in pat:
                    p, unit, _ = _one(p)
                    assert unit == [Block((t,), 1)]
        assert p == end
    want = {(x, y) for x in MASK for y in MASK if x != y and MASK[x] & MASK[y]}
    assert pairs == want, want - pairs
    print(f"PASS folds, 3000 independent parametrized points, all {len(pairs)} two-letter patterns")


def extreme():
    for k in list(range(1001)) + [2*10**1000, 2*10**1000-1, 2*10**10000]:
        q = ray(k)
        a = locate(q)
        assert a.representative == decode(a.blocks) == q and a.depth == k
        assert len(a.blocks) == (k if k < 7 else 3 + k % 2)
    assert locate(ray(2*10**1000)).blocks == (
        Block((0,), 1), Block((24,), 1), Block((2, 24), 10**1000-1))
    for i in (10**1000, 2**4096-1):
        word = unrank(i)
        assert rank(word) == i
        assert tuple(locate(follow(word)).expand()) == word
    print("PASS compressed depth 2*10^10000, rank 2^4096-1")


def bad_inputs():
    bad = [
        (locate, (5, 4, 3, 2)), (locate, (10, 8, 6, 0)),
        (locate, (0, 0, 0, 0)), (locate, (True, 0, 0, 1)),
        (locate, (1, 0, 1)), (rank, (0, 3)), (follow, (0, 24, 3)),
        (follow, (False,)), (unrank, -1), (level_size, -4),
        (decode, [Block((0,), 2)]), (decode, [Block((0, 24), 1), Block((24,), 20)]),
        (decode, [Block((0,), 1), Block((2, 34), 2)]),
        (decode, [Block((), 1)]), (decode, [Block((0,), 0)]),
    ]
    for fun, arg in bad:
        try:
            fun(arg)
        except ValueError:
            continue
        raise AssertionError((fun, arg))
    print(f"PASS {len(bad)} rejection cases")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    bad_inputs()
    counts()
    extreme()
    jumps()
    bounded()
    breadth()
