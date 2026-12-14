# Verification · 核验说明

## Primary source and scope

Jeff Rushall, Marcela Guttierez and Viola McCarty, [On the Complete Tree of Primitive Pythagorean Quadruples](https://math.colgate.edu/~integers/u73/u73.pdf), *Integers* 20 (2020), A73. See the [journal index](https://math.colgate.edu/~integers/vol20.html) and [archived record](https://doi.org/10.5281/zenodo.10792556).

* [Pages 9–14](https://math.colgate.edu/~integers/u73/u73.pdf#page=9) supply the equivalence classes, matrices, and inverse descent. The locator uses the same inverse algebra. The article already proves existence of the tree.
* [Pages 15–16](https://math.colgate.edu/~integers/u73/u73.pdf#page=15) give the construction and Figure 3. At the first child, the two even legs agree and the node also satisfies the child-of-trivial test. Apply both conditions. This retains the four children shown in the figure. The local sign rule in our Section 2 implements this convention.
* [Page 19](https://math.colgate.edu/~integers/u73/u73.pdf#page=19) gives the ordered example used in the README. [Pages 20–22](https://math.colgate.edu/~integers/u73/u73.pdf#page=20) describe the trivial and twin subtrees, including the Pell counts.
* [Open Problem 2 on page 23](https://math.colgate.edu/~integers/u73/u73.pdf#page=23) asks for location in this particular tree. The edge sequence and the representative address that question. Global numbering, compression, depth extrema and the counting results are additional. Numbering starts at zero. No order on siblings beyond the one specified in our paper is needed.

Searches by paper title, authors, problem wording, PPQ tree terminology and the first level widths did not identify an earlier solution giving this entire algorithm. A problem printed as open in 2020 can have subsequent solutions. This is an independent proposed answer with no priority claim or peer review.

## Reproduce

Run from this directory. The Python tests use only the standard library, with Python 3.10 or later and assertions enabled. The formal proofs use Lean 4.33.1, with no Mathlib dependency.

```sh
python3 tests/check.py
python3 tests/artifacts.py
sh formal/verify.sh --replay
```

The recorded checks passed. [Formal details and limits](formal/README.md) include the directions of the two list conventions. Every printed Lean dependency is drawn from `propext`, `Classical.choice` and `Quot.sound`.

| Check | Scope |
| --- | --- |
| [Forward generator](tests/check.py) | Direct transcription of the seven incoming-letter rows and exceptions. All 49,197 classes at depths 0–8. Check oriented output, exact transitions, two inverse implementations, minimum and maximum, index and inverse index. |
| Direct solution of (1) | Independently match $a^2+b^2=h^2-c^2$ for sorted nonnegative legs and gcd one. All 8,706 classes with $h\le501$ agree. There are 9,888 signed or reordered trials through height 51, including repeats at zero and ties. |
| Jump steps | Folded coordinate tested for $1\le r\le17$, $0\le v\le500$, $0\le k<40$. Compare whole jumps with individual inverses on 3,000 deterministic parametrized points, covering all 18 ordered patterns with two distinct labels and a common negative slot across both directions. |
| Large and invalid inputs | Selected depths through $2\cdot10^{10000}$, including exact verification by block decoding. Rank round-trips at $10^{1000}$ and $2^{4096}-1$. Fifteen rejection cases. |
| Counting | Formula versus transfer sums at all states through 1,000 steps, forward state distribution against all 101 rows of the level table. |
| [Artifacts](tests/artifacts.py) | Every pair among the 16 live states distinguished with at most two labels. All supported single or double patterns from all live states for seven repeat counts, 3,360 trials with 805 accepted. All 23 mathematical displays and 21 equation labels agree between languages. The four generated files reproduce byte for byte. The CLI examples pass. |

These tests exercise implementations. They do not replace the universal arguments.

## Rebuild data and papers

```sh
python3 code/tables.py states > results/states.csv
python3 code/tables.py levels > results/levels.csv
python3 code/tables.py rows > paper/rows.tex
python3 code/tables.py widths > paper/widths.tex
cd paper
tectonic -o ../output/pdf address.tex
tectonic -o ../output/pdf address-zh.tex
```

The papers use XeTeX and standard packages, with `xeCJK` in the Chinese version. The build uses Songti SC and PingFang SC if available and Fandol otherwise. Different fonts and PDF metadata can change pagination or file hashes. Both deposited versions have ten pages.

## 结论边界

这是对原文公开问题 2 的独立解答。原论文已构造树、证明其完备性并使用逆矩阵下降。本文给出原树坐标顺序的恢复、快速路径压缩、解码、编号转换及层宽与高度极值证明。题目在 2020 年原文中列为公开问题，检索不能排除其他人后来已有解答。各项成果均为研究预印本。
