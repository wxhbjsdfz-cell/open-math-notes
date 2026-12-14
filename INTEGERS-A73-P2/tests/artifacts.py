"""Check the paper examples, displays, state minimality, stored results and CLI."""
import itertools
import json
import re
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(HERE / "code"))
from ppq import EDGES, LABELS, MASK, START, Block, decode, follow, locate  # noqa: E402
from rank import rank, unrank  # noqa: E402
from tables import levels, table  # noqa: E402


def displays():
    def extract(name):
        text = (HERE / "paper" / name).read_text(encoding="utf8")
        for inc in ("rows", "widths"):
            assert "\\input{" + inc + ".tex}" in text
        eqs = re.findall(r"\\\[(.*?)\\\]", text, re.S)
        assert re.findall(r"\\tag{(\d+)}", text) == [str(x) for x in range(1, 22)]
        return eqs

    eqs = extract("address.tex")
    assert len(eqs) == 23 and eqs == extract("address-zh.tex")
    for name in ("levels", "states", "rows", "widths"):
        path = ("results/" + name + ".csv" if name in ("levels", "states")
                else "paper/" + name + ".tex")
        assert (HERE / path).read_bytes() == table(name).encode("utf8")
    print("PASS 23 shared displays, 21 equation labels and 4 generated files")


def states():
    # Test all pairs of live states by actual words of length at most two.
    entries = list(EDGES)
    paths = {START: ()}
    for _ in range(4):
        for s, path in list(paths.items()):
            for label, dst in EDGES[s].items():
                paths.setdefault(dst, path+(label,))
    assert len(paths) == 16

    def accepts(s, word):
        for t in word:
            if t not in EDGES[s]:
                return False
            s = EDGES[s][t]
        return True

    pairs = set()
    for (i, s), (j, t) in itertools.combinations(enumerate(entries), 2):
        diff = EDGES[s].keys() ^ EDGES[t].keys()
        if diff:
            continue
        pairs.add((i, j))
        word = (0, 3) if i == 2 else (24, 3)
        assert accepts(s, word) != accepts(t, word)
    assert pairs == {(1, 10), (2, 5), (7, 11), (9, 13), (12, 15)}

    # Compare the closed forms in levels.csv against forward propagation.
    row = {s: int(s == START) for s in entries}
    total = 0
    for k, size, offset, twins, trivial, _ in levels():
        assert sum(row.values()) == size and total == offset
        assert sum(row[s] for s in entries if s.twin) == twins
        assert sum(row[s] for s in entries if s.trivial) == trivial
        total += size
        nxt = {s: 0 for s in entries}
        for s in entries:
            for t in EDGES[s].values():
                nxt[t] += row[s]
        row = nxt
    print("PASS every state pair distinguished, all widths and boundary counts through 100")

    # Every one- or two-letter pattern supported for repeats, from every state.
    # The expanded checker does not use the compressed cycle or power code.
    n = ok = 0
    for prefix in paths.values():
        for length in (1, 2):
            for pattern in itertools.product(LABELS, repeat=length):
                if not (MASK[pattern[0]] & MASK[pattern[-1]]):
                    continue
                for c in (2, 3, 4, 5, 7, 12, 33):
                    n += 1
                    word = prefix + pattern*c
                    blocks = [Block((t,), 1) for t in prefix] + [Block(pattern, c)]
                    if accepts(START, word):
                        ok += 1
                        assert decode(blocks) == follow(word)
                    else:
                        try:
                            decode(blocks)
                        except ValueError:
                            continue
                        raise AssertionError(word)
    print(f"PASS {n} repeated-block checks including {ok} valid cases")


def cli():
    def call(*args):
        cmd = [sys.executable, str(HERE / "code" / "address.py"), *map(str, args)]
        return json.loads(subprocess.check_output(cmd))

    assert call("find", 25, 16, 12, 15, "--plain") == {
        "point": [25, 12, 16, 15], "depth": 3, "blocks": [[[0], 1], [[2], 1], [[0], 1]],
        "index": 9, "path": [0, 2, 0],
    }
    assert call("seek", 9) == call("read", 0, 2, 0)
    assert call("count", 8) == {"depth": 8, "width": 39280, "min_height": 41}
    assert call("seek", 0) == call("read")
    assert follow(unrank(9)) == locate((25, 16, 12, 15)).representative
    assert rank((0, 2, 0)) == 9
    print("PASS CLI, source example and root")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    displays()
    states()
    cli()
