#!/usr/bin/env python3
"""A constructive bijection for pattern 31542 with 5 and 4 barred and Callan's words.

Gaps, groups and Python list indices start at zero. A move is (group, length),
where length is the number of active gaps retained in that group. The special
move (0,0) inserts a new minimum at the beginning. See Sections 2--4.
"""
from __future__ import annotations

import argparse
from collections.abc import Sequence

Move = tuple[int, int]
FRONT = (0, 0)


def is_word(w: Sequence[int]) -> bool:
    """Check the three conditions in Callan's comment on OEIS A137550."""
    previous = zeros = 0
    for i, b in enumerate(w):
        if not isinstance(b, int) or not 0 <= b <= i:
            return False
        if b == 0:
            zeros += 1
        elif 1 <= b-zeros <= previous:
            return False
        else:
            previous, zeros = b, 0
    return True


def active_groups(p: Sequence[int]) -> list[list[int]]:
    """Group active gaps by their first following nonrecord, in linear time."""
    maxima = [0]
    for x in p:
        maxima.append(max(maxima[-1], x))
    # A gap before p[i] has prefix maximum maxima[i]. The sentinel stands
    # for no later nonrecord. It exceeds all permutation entries.
    next_value = len(p)+1
    blocks = [[]]
    for i in range(len(p), -1, -1):
        if i < len(p) and p[i] < maxima[i]:
            next_value = p[i]
            blocks.append([])
        if maxima[i] < next_value:
            blocks[-1].append(i)
    return [group[::-1] for group in reversed(blocks) if group]


def history(p: Sequence[int]) -> list[Move]:
    """Delete successive minima and recover the forward insertion history."""
    p = list(p)
    if sorted(p) != list(range(1, len(p)+1)):
        raise ValueError("expected a permutation of 1 through n")
    result = []
    while p:
        gap = p.index(1)
        p.pop(gap)
        p = [x-1 for x in p]
        if gap == 0:
            result.append(FRONT)
            continue
        for index, group in enumerate(active_groups(p)):
            if gap in group:
                result.append((index, len(group)-group.index(gap)))
                break
        else:
            raise ValueError("a 312 has no required descending witness pair")
    return result[::-1]


def replay(moves: Sequence[Move]) -> list[int]:
    """Realize a history by inserting actual minima."""
    p = []
    for index, length in moves:
        gap = 0
        if (index, length) != FRONT:
            groups = active_groups(p)
            if not (0 <= index < len(groups) and 1 <= length <= len(groups[index])):
                raise ValueError("invalid group or retained length")
            gap = groups[index][-length]
            if gap == 0:
                raise ValueError("use the front move for gap zero")
        p = [x+1 for x in p]
        p.insert(gap, 1)
    return p


def peel_history(moves: Sequence[Move]) -> tuple[list[Move], list[int]]:
    """Detach the oldest secondary group and return the smaller moves and path.

    A zero denotes an unmarked unit step. A positive integer is the full
    size of a marked step. The all-front case is handled by the caller.
    """
    s = next(i for i, step in enumerate(moves) if step != FRONT)
    r = [moves[s][1]]
    extra = [0]
    smaller = []
    oldest = 1
    for group, size in moves[s+1:]:
        if group == oldest:
            r.append(size)
            extra.append(0)
        else:
            smaller.append((group, size))
            extra[-1] += 1
            if group == 0 and size > 0:
                oldest += 1
    steps = [0]*(s+len(r)-1)
    for i, (length, e) in enumerate(zip(r, extra)):
        steps[s+i-length] = 1+e
    return smaller, steps


def rebuild_history(smaller: Sequence[Move], steps: Sequence[int]) -> list[Move]:
    marks = [(i, w-1) for i, w in enumerate(steps) if w]
    s = len(steps)-len(marks)+1
    out = [FRONT]*s
    oldest, pos = 1, 0
    for i, (place, e) in enumerate(marks):
        out.append((oldest if i else 0, s+i-place))
        for group, size in smaller[pos:pos+e]:
            out.append((group, size))
            if group == 0 and size > 0:
                oldest += 1
        pos += e
    if pos != len(smaller) or not marks:
        raise ValueError("inconsistent path")
    return out


def peel_word(w: Sequence[int]) -> tuple[list[int], list[int]]:
    """Scan backward from the sentinel n, ending at the compulsory suffix 01."""
    row = list(w) + [len(w)]
    steps = []
    while row[-1] > 1:
        b = row.pop()
        if row[-1]:
            steps.append(b-row[-1])
        else:
            steps.append(0)
            row[-1] = b-1
    if row[-2:] != [0, 1]:
        raise ValueError("invalid terminal word")
    return row[:-2], steps[::-1]


def rebuild_word(smaller: Sequence[int], steps: Sequence[int]) -> list[int]:
    row = [*smaller, 0, 1]
    for step in steps:
        if step:
            row.append(row[-1]+step)
        else:
            b = row.pop()
            row.extend([0, b+1])
    if row[-1] != len(row)-1:
        raise ValueError("wrong sentinel")
    return row[:-1]


def to_word(p: Sequence[int]) -> list[int]:
    """Send a valid permutation to a Callan word, preserving the statistic."""
    moves = history(p)
    stack = []
    while any(move != FRONT for move in moves):
        moves, path = peel_history(moves)
        stack.append(path)
    word = [0]*len(moves)
    while stack:
        word = rebuild_word(word, stack.pop())
    return word


def to_permutation(w: Sequence[int]) -> list[int]:
    """Send a Callan word to an avoiding permutation. No search is needed."""
    if not is_word(w):
        raise ValueError("invalid Callan word")
    w = list(w)
    stack = []
    while any(w):
        w, path = peel_word(w)
        stack.append(path)
    moves = [FRONT]*len(w)
    while stack:
        moves = rebuild_history(moves, stack.pop())
    return replay(moves)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("direction", choices=("word", "permutation"))
    parser.add_argument("values", nargs="*", type=int)
    args = parser.parse_args()
    try:
        transform = to_word if args.direction == "word" else to_permutation
        print(*transform(args.values))
    except ValueError as error:
        parser.error(str(error))
