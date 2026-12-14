# Evidence and scope

## Statement and background

Amiram Eldar asked about the density on 19 March 2021. The [OEIS entry](https://oeis.org/A342729) and its [versioned source](https://github.com/oeis/oeisdata/blob/7d95608e7c94f8570f34ba7b8b77a32e1aad2c60/seq/A342/A342729.seq) give a question about all positive integers. The b-file is a finite reference table.

[OEIS A066323](https://oeis.org/A066323) records the two possible changes of the digit sum and Kevin Ryde's explanation of the base $-4$ substitution. See also Walter Penney, [A “Binary” System for Complex Numbers](https://doi.org/10.1145/321264.321274), *J. ACM* 12 (1965), 247–248. The proof includes the substitution, its weight and uniqueness up to leading zeros.

On 14 December 2026, searches by A342729, “self numbers” with negative bases, “negabase”, “base -4” and “3/20”, and GitHub code, commit and issue searches did not locate a previous resolution of the density question. Indexing and search coverage are incomplete. No claim of priority or of acceptance by OEIS is made.

## Lean proof map

The file [SelfNumbers.lean](formal/SelfNumbers.lean) imports only `Init`. Its parameter `n : Nat` permits 0 and the count `H n` covers positive integers through `n` inclusive.

| Declaration | Statement checked by Lean |
| --- | --- |
| `digit_bounds`, `s_pair`, `step` | The low digits give the required decomposition and the digit sum changes by $1$ or $-4$. |
| `gen_pair`, `realize`, `covered`, `holes` | Every generator has one of the indicated offsets. Admissible digit pairs have witnesses. The three omitted values have no generator. |
| `classification`, `first`, `partial_count`, `exact_count` | The two initial self numbers, exact interval formula and count at each cutoff. |
| `discrepancy`, `small_sum`, `density` | For $B_m\le N<B_{m+1}$ one has $0\le20H(N)-3N\le 9s(m)+73$. The digit sum is sublinear. |
| `value`, `same_weight`, `pack_spec`, `expansion` | Real and imaginary parts of a finite bit string, weight uniqueness, the four-bit coding, and existence for every nonnegative input. |
| `equiv_self`, `complex_eq`, `A342729` | Equivalence of the two definitions, equality of their counts and density in the original radix. |

For each integer $k>0$ the last theorem gives $k\,|20H(N)-3N|\le N$ eventually, hence $|H(N)/N-3/20|\le 1/(20k)$ for all sufficiently large $N$. There are no assumptions about the sequence. `sh formal/verify.sh` builds from source and checks the axiom printouts for the six public results. Adding `--replay` runs `leanchecker --fresh`. The checked dependencies are `propext`, `Classical.choice` and `Quot.sound`. Both compilation with warnings treated as errors and fresh kernel replay passed under Lean 4.33.1.

The general negative-radix results, sharp order of the discrepancy, distributional limit and Python implementations are outside these formal statements.

## Independent calculation

[tests/check.py](tests/check.py) divides Gaussian integers by $i-1$ after extracting the low bit by parity. It marks all possible images through 70,000 directly. The nonnegative digit sum rules out any larger generator for those targets. For every other radix from $-2$ to $-18$ the test uses a two-digit reduction through 6,000. Every prefix count and every self number in these ranges agreed with the fast algorithm. Round-trip tests include ranks up to $10^{90}$. The calculation also reproduces the eight prefix counts in the OEIS comment.

The optional comparison uses Eldar's [b-file](https://oeis.org/A342729/b342729.txt). All 10,000 rows agreed. The SHA-256 of the downloaded file is `0005432aecd08ccd1231b2d2f2523db47617e544330f5b861855a7d679c22c14`. A later revision or different line endings will be reported as a changed snapshot.

```sh
curl -fL https://oeis.org/A342729/b342729.txt -o /tmp/b342729.txt
python3 tests/check.py --oeis /tmp/b342729.txt
```

## Paper build

From the problem folder run the commands below. The checked PDFs used Tectonic 0.17.0. The Chinese source selects Songti SC and PingFang SC when installed, with Fandol fallbacks. Fonts may change line breaks.

```sh
cd paper
tectonic -o ../output/pdf self-numbers.tex
tectonic -o ../output/pdf self-numbers-zh.tex
```
