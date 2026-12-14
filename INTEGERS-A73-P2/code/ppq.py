"""Addresses in Rushall, Guttierez & McCarty's PPQ tree (Integers 20, A73).

Height is FIRST. Each edge label is an integer in LABELS, not a character.
The public functions take arbitrary-precision integers and need no packages.
"""
from collections import deque
from collections.abc import Iterable, Iterator
from dataclasses import dataclass
from math import gcd
from typing import NamedTuple

Point = tuple[int, int, int, int]
ROOT = (1, 0, 0, 1)
LABELS = (0, 2, 3, 4, 23, 24, 34)
# Bits 0,1,2 denote columns 2,3,4.
MASK = dict(zip(LABELS, (0, 1, 2, 4, 3, 5, 6)))
LABEL = {mask: letter for letter, mask in MASK.items()}
SWAP = {0: 0, 2: 3, 3: 2, 4: 4, 23: 23, 24: 34, 34: 24}


def normalize(point: Iterable[int]) -> Point:
    """Forget leg signs. Move the odd leg to the end, keeping even-leg order."""
    q = tuple(point)
    if len(q) != 4 or any(type(t) is not int for t in q):
        raise ValueError("expected four integers h x y z")
    h, *legs = map(abs, q)
    if not h or sum(t*t for t in legs) != h*h:
        raise ValueError("need h != 0 and h² = x² + y² + z²")
    if gcd(h, *legs) != 1:
        raise ValueError("need primitive coordinates")
    x, y = (t for t in legs if t % 2 == 0)
    z, = (t for t in legs if t % 2 == 1)
    return h, x, y, z


def transform(q: Point, label: int) -> Point:
    """Apply a matrix without checking the tree rules."""
    h, x, y, z = q
    mask = MASK[label]
    if mask & 1:
        x = -x
    if mask & 2:
        y = -y
    if mask & 4:
        z = -z
    t = h + x + y + z
    return h+t, t-x, t-y, t-z


class State(NamedTuple):
    twin: bool
    trivial: bool
    # Bits for the slots i with h - sum(other two legs) >= 0.
    allowed: int
    # Of those, the slots with equality.
    zeros: int


START = State(True, True, 7, 3)


def state(q: Point) -> State:
    """State of a point already in tree orientation."""
    h, x, y, z = q
    d = x+y+z-h
    good = sum(1 << i for i, a in enumerate(q[1:]) if a >= d)
    zero = sum(1 << i for i, a in enumerate(q[1:]) if a == d)
    return State(x == y, y == 0, good, zero)


def _edges(s: State) -> Iterator[tuple[int, State]]:
    if s == START:
        yield 0, State(True, False, 3, 3)
        return
    for label, mask in MASK.items():
        if s.twin and label in (3, 34):
            continue
        if s.trivial and mask & 2:
            continue
        omitted = 7 ^ mask if label >= 10 else 0
        if omitted and not (omitted & s.allowed):
            continue
        twin = s.twin and (mask & 3) in (0, 3)
        trivial = bool(omitted & s.zeros)
        zeros = 2 if s.trivial else 0
        yield label, State(twin, trivial, mask | zeros, zeros)


def _graph() -> dict[State, dict[int, State]]:
    todo = deque([START])
    graph = {}
    while todo:
        s = todo.popleft()
        if s not in graph:
            graph[s] = dict(_edges(s))
            todo.extend(graph[s].values())
    return graph


EDGES = _graph()


class Block(NamedTuple):
    """Concatenate 'pattern' exactly 'count' times, then take the next block."""
    pattern: tuple[int, ...]
    count: int


@dataclass(frozen=True)
class Address:
    representative: Point
    blocks: tuple[Block, ...]

    @property
    def depth(self) -> int:
        return sum(len(b.pattern) * b.count for b in self.blocks)

    def expand(self) -> Iterator[int]:
        for b in self.blocks:
            for _ in range(b.count):
                yield from b.pattern


def _one(q: Point) -> tuple[Point, list[Block], bool]:
    """One upward step. The sign is taken before absolute values."""
    h, x, y, z = q
    d = x+y+z-h
    mask = sum(1 << i for i, a in enumerate(q[1:]) if a > d)
    p = h-d, abs(d-x), abs(d-y), abs(d-z)
    return p, [Block((LABEL[mask],), 1)], p[1] == p[2]


def _fold(v: int, r: int, k: int) -> int:
    """k iterations of v -> abs(v-r)."""
    t, w = divmod(v, r)
    if k <= t:
        return v-k*r
    return r-w if (k-t) & 1 else w


def _jump(q: Point) -> tuple[Point, list[Block], bool]:
    """Upward blocks in the original slot coordinates. No sorting between steps."""
    h, *a = q
    i, j, k = sorted(range(3), key=a.__getitem__, reverse=True)
    r = h - a[i]
    if h < 32*r:
        return _one(q)
    u, v = a[j], a[k]
    n = u // r - 3
    p = min(n, v // r)
    blocks = []
    single = LABEL[1 << i]
    if p:
        blocks.append(Block((single,), p))
    if n > p:
        # In the tail the minor leg folds across r every other step.
        def letter(t: int) -> int:
            other = k if t & 1 else j
            mask = 1 << i
            if _fold(v, r, t) < r:
                mask |= 1 << other
            return LABEL[mask]

        pairs, last = divmod(n-p, 2)
        if pairs:
            blocks.append(Block((letter(p), letter(p+1)), pairs))
        if last:
            blocks.append(Block((letter(p),), 1))
    un, vn = u-n*r, _fold(v, r, n)
    hn = (un*un + vn*vn + r*r) // (2*r)
    if n & 1:
        j, k = k, j
    a[i], a[j], a[k] = hn-r, un, vn
    return (hn, *a), blocks, False


def locate(point: Iterable[int], *, accelerated: bool = True) -> Address:
    """Locate the equivalence class. Default cost O(log h) integer operations."""
    q = original = normalize(point)
    stack = []
    step = _jump if accelerated else _one
    while q != ROOT:
        q, blocks, twin = step(q)
        stack.append((blocks, twin))
    # The permutation maps raw columns into the orientation used by the tree.
    swap = False
    result = []
    for blocks, twin in reversed(stack):
        if twin:
            # Only singleton steps can require an orientation correction.
            letter = blocks[0].pattern[0]
            if (SWAP[letter] if swap else letter) in (3, 34):
                swap = not swap
        for b in reversed(blocks):
            pat = tuple(SWAP[t] if swap else t for t in reversed(b.pattern))
            if result and pat != (0,) and result[-1].pattern == pat:
                result[-1] = Block(pat, result[-1].count + b.count)
            else:
                result.append(Block(pat, b.count))
    h, x, y, z = original
    representative = (h, y, x, z) if swap else original
    return Address(representative, tuple(result))


def follow(word: Iterable[int]) -> Point:
    """Read a plain path, checking every edge in order."""
    q = ROOT
    s = START
    for label in word:
        if type(label) is not int or label not in EDGES[s]:
            raise ValueError("inadmissible edge")
        s = EDGES[s][label]
        q = transform(q, label)
    return q

def _advance(s: State, pattern: tuple[int, ...], count: int) -> State:
    """Validate a whole block, skipping complete cycles of the state map."""
    seen = {}
    while count:
        if s in seen:
            count %= seen[s] - count
            if not count:
                break
            seen.clear()
        seen[s] = count
        for t in pattern:
            if t not in EDGES[s]:
                raise ValueError("inadmissible edge")
            s = EDGES[s][t]
        count -= 1
    return s


def _power(q: Point, pattern: tuple[int, ...], count: int, common: int) -> Point:
    """For repeated blocks, every letter fixes the same null direction."""
    times, extra = divmod(count, 4)
    for _ in range(extra):
        for t in pattern:
            q = transform(q, t)
    if not times:
        return q
    # If i is a shared negative leg, h - leg[i] is invariant and the
    # two remaining legs undergo a translation after four periods.
    i = (common & -common).bit_length()  # point indexing includes h
    r = q[0]-q[i]
    trial = q
    for _ in range(4):
        for t in pattern:
            trial = transform(trial, t)
    a = list(q)
    u, v = (j for j in (1, 2, 3) if j != i)
    for j in (u, v):
        a[j] += times*(trial[j]-q[j])
    a[0] = (a[u]**2 + a[v]**2 + r*r) // (2*r)
    a[i] = a[0]-r
    return tuple(a)


def decode(blocks: Iterable[Block]) -> Point:
    """Check a compressed path and evaluate it without expanding any repeats.

    Each pattern has length one or two. A repeated pattern must have a
    common negative slot, as all repeated blocks produced by locate do.
    """
    q = ROOT
    s = START
    for pattern, count in blocks:
        if type(count) is not int or count <= 0 or len(pattern) not in (1, 2):
            raise ValueError("invalid block")
        common = 7
        for label in pattern:
            if type(label) is not int or label not in MASK:
                raise ValueError("invalid label")
            common &= MASK[label]
        if count > 1 and not common:
            raise ValueError("repeated pattern needs a common negative slot")
        s = _advance(s, pattern, count)
        q = _power(q, pattern, count, common)
    return q
