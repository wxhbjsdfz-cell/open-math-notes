# Evidence and scope

## Questions and prior work

1. [MathOverflow 516096](https://mathoverflow.net/q/516096), posted by user600777 on 16 October 2026, asks whether the proposed diagonal agrees with the permutation count for every length. On 14 December 2026, the question page showed no posted answer.
2. [OEIS A137550](https://oeis.org/A137550), submitted by Lara Pudwell on 25 April 2008, gives the permutation class. [This snapshot](https://github.com/oeis/oeisdata/blob/7d95608e7c94f8570f34ba7b8b77a32e1aad2c60/seq/A137/A137550.seq) includes David Callan's comment of 14 October 2012 conjecturing an interpretation in terms of words. A run of zero or more zeros between consecutive positive letters gives exactly condition (1) of the paper. The case of zero intervening zeros incorporates his adjacent-letter condition.
3. Pudwell already gives a prefix-based enumeration scheme for this class. See [the published paper](https://doi.org/10.37236/301), in particular Section 5.1 and Figure 19 of [the author's copy](https://faculty.valpo.edu/lpudwell/papers/EJC_barredpatterns2.pdf). The present argument uses successive insertions of a minimum and a bijection with the words. The limit theorem uses the [continuity theorem for moment generating functions](https://doi.org/10.1214/aoms/1177731541).

Searches by A137550, the two pattern descriptions, Callan's conjecture, and the title and number of the MathOverflow question did not locate an earlier solution of these two specific conjectures. That search is incomplete. The papers are research preprints without peer review or a claim of priority. No endorsement by the original contributors is implied.

## Proof map

| Sections | What is proved | Main points to check |
| --- | --- | --- |
| 1–2 | The possible insertions are exactly the moves (3). | Deletion of the minimum preserves every required witness pair. The first following nonrecord and the preceding maximum decide whether a gap is active. |
| 3 | The word recurrence and a path description. | The final sentinel carries no weight. When it is one, the preceding zero is compulsory. A marked unit step is different from an unmarked unit step. |
| 4 | Statistic-preserving bijection in both directions. | After its birth the oldest secondary group stays last. Updates of unchanged size are recorded. The numbers of intervening moves recover the entire interleaving. |
| 5 | Functional equation and fixed-statistic polynomials. | The excesses sum to the length of the smaller word. Extracting coefficients is formal, without an assumption of convergence. |
| 6–8 | A uniform multiplicative asymptotic on positive compact weight intervals. | The mean of the order-$1/n$ correction vanishes. Summability controls the magnitude of the quotients. Iterating the near-Poisson transition bounds oscillations and yields a uniform Cauchy estimate. |
| 9 | Normal limit and first two moments for records. | The real moment generating functions require only uniformity near weight one and continuity of the limiting quotient. Exponential moment bounds justify moment convergence. |

The first four sections are independent of the asymptotic analysis. The mathematical proofs are in the [English](output/pdf/triangle.pdf) and [Chinese](output/pdf/triangle-zh.pdf) papers. An additional Lean proof covers the original recurrence and the equality of the two unweighted counts. The computational tests below that proof are finite.

## Formal verification

With Lean 4.33.1 on the path, run `sh formal/verify.sh --replay` from the problem directory. This uses only the standard distribution. All five modules compiled with warnings treated as errors and passed fresh kernel replay. The checked theorems use only `propext`, `Classical.choice` and `Quot.sound` or a subset of them.

The proof of [`Barred.MO516096`](formal/Answer.lean) uses [the original five-position condition](formal/Pattern.lean), confirms the exact [multiset of successor states](formal/Profiles.lean), then uses an independent [discrete difference argument](formal/DIRECT.md) formalized in [History.lean](formal/History.lean). It constructs an example of the required integer array, proves uniqueness on the triangular region, and identifies the diagonal for every positive length.

[`Barred.A137550`](formal/Words.lean) proves the counting equality for the word conjecture at every length, including zero. Both lists are characterized by their original predicates and proved free of duplicates. See [formal/README.md](formal/README.md) for a declaration map. The particular statistic-preserving bijection, the generating function, fixed-statistic polynomials, asymptotics and limit law remain written proofs.

## Independent checks

Run from this directory with Python 3.10 or later. The recorded checks used Python 3.13. No script downloads external data.

```sh
python3 tests/check.py
python3 tests/artifacts.py
python3 tests/exhaustive.py --max-n 10
```

* [check.py](tests/check.py) implements the original two-row recurrence separately from the subtraction-free prefix sums in [triangle.py](code/triangle.py). All 251 diagonal values through $n=250$ agree. Direct path summation (7) agrees through 120. Through 70 the full coefficient distributions agree with six integer specializations, including two negative weights and zero. Each of the 26 polynomials with $0\le k\le25$ agrees with those coefficients through length 70.
* The same script tests all ranks at lengths 0 through 9, plus the first, last and 12 deterministically sampled ranks at each of lengths 13, 25, 50, 100 and 250. It checks the order after reversing the word and tests inverse maps. It also checks the Poisson cancellation and the two derivative formulas at rational arguments. These last checks do not bound the remainders in the proof.
* [artifacts.py](tests/artifacts.py) compares all 37 displayed equations between the two languages after omitting localized text. It checks the two printed tables, the worked example, the initial counts, the first four nonempty triangle rows and the first four fixed-statistic polynomials.
* [exhaustive.py](tests/exhaustive.py) directly quantifies over the triples and their possible witnesses, bypassing the insertion rule. It examines every permutation and every word subject only to the coordinate bounds, separately testing the word conditions. For each allowed permutation it tests every gap by actual insertion, including children of length 11 for the parents of length 10. The image set equals the word set at every tested length and no collisions occur. Both compositions are the identity and the statistics agree individually. The default bound without `--max-n` is 8.

## Reference data and regeneration

The first 25 terms, indexed from zero, reconstruct the [OEIS b-file](https://oeis.org/A137550/b137550.txt) byte for byte including the header. The SHA-256 digest on 14 December 2026 was `506bb804086fe423c56a47f6ec3c9156f01263ba283ddea0a77f61fcd53e26cd`. The default test checks this digest. To compare with a downloaded file, run `python3 tests/check.py --oeis /path/to/b137550.txt`. A later change to the file, including its line endings, can affect the byte check.

```sh
for table in counts distribution coefficients growth
do
    python3 code/tables.py "$table" > "/tmp/mo516096-$table.csv"
    diff -u "results/$table.csv" "/tmp/mo516096-$table.csv"
done
```

[Counts](results/counts.csv), [distributions](results/distribution.csv) and [nonzero binomial coefficients](results/coefficients.csv) are exact integers. The [growth table](results/growth.csv) uses exact counts up to 4,000 and floating-point ratios. The first ratio uses (10), and the second is the consecutive count ratio divided by $\exp(z_n/2)$. Values are rounded to nine decimal places, with possible final-place differences across platforms. The samples do not enclose the limiting constant.

## Typesetting

The two PDFs were generated with Tectonic 0.17.0. The Chinese source selects Songti SC and PingFang SC if present, with Fandol fallbacks. Substituting fonts may change pagination.

```sh
cd paper
tectonic -o ../output/pdf triangle.tex
tectonic -o ../output/pdf triangle-zh.tex
```
