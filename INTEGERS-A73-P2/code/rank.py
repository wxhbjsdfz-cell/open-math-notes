"""Breadth-first indices for the A73 PPQ tree. The root has index 0."""
from collections.abc import Iterable
from dataclasses import dataclass

from ppq import EDGES, START, State

TOP = EDGES[START][0]


def _weight(s: State) -> int:
    return 2 - s.twin - s.trivial


D = {s: sum(_weight(t) for t in row.values()) - 5*_weight(s)
     for s, row in EDGES.items() if s != START}


def _pell(n: int) -> tuple[int, int]:
    """Return P_n, P_(n+1) by doubling."""
    a, b = 0, 1
    for bit in bin(n)[2:]:
        a, b = 2*a*(b-a), a*a+b*b
        if bit == "1":
            a, b = b, a+2*b
    return a, b


@dataclass
class _Scale:
    n: int = 0
    p: int = 0
    q: int = 1
    three: int = 1
    five: int = 1

    @classmethod
    def at(cls, n: int) -> "_Scale":
        return cls(n, *_pell(n), 3**(n//2), 5**n)

    def down(self) -> None:
        """Replace n by n-1."""
        if self.n % 2 == 0:
            self.three //= 3
        self.n -= 1
        self.five //= 5
        self.p, self.q = self.q-2*self.p, self.p

    def up(self) -> None:
        """Replace n by n+1."""
        if self.n % 2 == 1:
            self.three *= 3
        self.n += 1
        self.five *= 5
        self.p, self.q = self.q, self.p+2*self.q

    def count(self, s: State) -> int:
        """Number of paths of length n starting at a nonroot state."""
        weight = _weight(s)*self.five + D[s]*((self.five-1)//4)
        twins = (self.q + (self.p if 23 in EDGES[s] else 0)) if s.twin else 0
        boundary = (s.zeros & 2) if self.n % 2 else s.trivial
        trivial = self.three if boundary else 0
        return (weight + twins + trivial)//2

    def offset(self) -> int:
        """Number of vertices at levels 0 through n inclusive."""
        return 1 + ((self.five-1)//4 + (self.p+self.q-1)//2
                    + (self.three-1)//2)//2


def level_size(depth: int) -> int:
    if type(depth) is not int or depth < 0:
        raise ValueError("invalid depth")
    return 1 if not depth else _Scale.at(depth-1).count(TOP)


def rank(path: Iterable[int]) -> int:
    """Global zero-based index in length-then-lexicographic order."""
    word = tuple(path)
    if not word:
        return 0
    if type(word[0]) is not int or word[0] != 0:
        raise ValueError("initial label must be 0")
    s = TOP
    scale = _Scale.at(len(word)-1)
    index = scale.offset()
    for label in word[1:]:
        if type(label) is not int or label not in EDGES[s]:
            raise ValueError("inadmissible edge")
        scale.down()
        for t, nxt in EDGES[s].items():
            if t == label:
                s = nxt
                break
            index += scale.count(nxt)
    return index


def unrank(index: int) -> tuple[int, ...]:
    """Inverse global index. Does not enumerate earlier addresses."""
    if type(index) is not int or index < 0:
        raise ValueError("invalid index")
    if not index:
        return ()
    scale = _Scale()
    index -= 1
    while index >= (width := scale.count(TOP)):
        index -= width
        scale.up()
    s = TOP
    path = [0]
    while scale.n:
        scale.down()
        for t, nxt in EDGES[s].items():
            width = scale.count(nxt)
            if index < width:
                s = nxt
                path.append(t)
                break
            index -= width
    return tuple(path)
