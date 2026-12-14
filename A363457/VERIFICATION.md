# Evidence and scope

## The question

Amiram Eldar's [A363457](https://oeis.org/A363457) of 3 June 2023 asks for the asymptotic growth of the positions of [A129912](https://oeis.org/A129912) in [A025487](https://oeis.org/A025487). The entry suggests a constant times a fixed power as an empirical possibility. The [versioned OEIS source](https://github.com/oeis/oeisdata/blob/7d95608e7c94f8570f34ba7b8b77a32e1aad2c60/seq/A363/A363457.seq) records the question.

The unrestricted counting problem is classical. See [Hardy and Ramanujan](https://doi.org/10.1112/plms/s2-16.1.112) and [Cohen Antonir and Shapira](https://arxiv.org/abs/2207.09410). See also the related [paper by Richmond](https://doi.org/10.1016/0022-314X(76)90085-8), cited for context only. No estimate from it is invoked. The external prime number theorem estimates used in the proof are implied by Corollaries 1.2 and 1.3 of [Johnston and Yang](https://arxiv.org/pdf/2204.01980v2).

Searches on 14 December 2026 by sequence numbers, distinct primorial products, nonincreasing prime exponents and the rank problem did not identify an earlier answer to the specific question. Search coverage is incomplete. The preprint makes no claim of historical priority or endorsement by OEIS.

## Proof map

| Section | Result | Point to check |
| --- | --- | --- |
| 1 | Products correspond to multiplicity vectors. | Consecutive prime exponent differences recover all the coordinates. |
| 2 | Three terms of a prime sum. | The counting measure is for $\log P_j=\vartheta(p_j)$, with the change of variable justified by bounds on both $\vartheta$ and $\pi$. |
| 3 | Positive correction to the leading exponent. | Tilt to a slightly larger parameter for a lower bound. Compare the two families at the same log threshold. This proves Theorem 1 independently of Theorem 2. |
| 4 | Next coefficient, inversion and regular variation. | Transfer an error through $\log R_\infty\circ(\log R_q)^{-1}$ using its bounded derivative on the final increasing branch. |
| 5 | Characteristic function bounds. | For high frequencies count exceptional integers first, then use the fact that each consecutive weight difference is the logarithm of a different prime. |
| 6 | Relative counting error through order $M^{-2}$. | Smoothing controls even an endpoint atom. The pole, third cumulant and fourth cumulant all contribute to the first correction. |
| 7 | Exact integer selection and counting. | Every missing prefix has a unique first rejection. The memory parameter changes the partition of the work, preserving the result. |

Theorems 1 and 2 are proved in the [English](output/pdf/primorial-ranks.pdf) and [Chinese](output/pdf/primorial-ranks-zh.pdf) papers. There is no proof-assistant verification of these analytic arguments. None of the numerical tests establishes an asymptotic statement.

## Integer checks

Run from this folder. Python 3.13 was used for the checks. These programs do not download anything.

```sh
python3 tests/check.py --reference --static
python3 tests/binary_check.py --max-n 100000000
python3 code/tables.py > /tmp/primorial-ranks.csv
diff -u results/ranks.csv /tmp/primorial-ranks.csv
```

* [check.py](tests/check.py) enumerates integers by nonincreasing prime exponents. To recognize distinct primorial products, every drop including the final drop to zero must be at most one. This direct enumeration checked all 248 distinct products through $10^{15}$ and 425 thresholds using five storage limits, including a limit of one. A static factor split also checked every listed rank with $n\le10^6$.
* With `--reference`, the same enumerator reconstructs three OEIS files. It counts ranks by binning all unrestricted products through the 10,000th distinct product, avoiding a full sort of almost nine million values. The selector supplies a proposed final threshold, whose rank and membership are verified by enumeration. The program checks the byte digests below, including the five final blank lines of b025487.txt.
* [binary_check.py](tests/binary_check.py) imports no project code. It uses a prime sieve, another split of the distinct factors and a decreasing column index to check the rank and endpoint exactly. It recodes unrestricted exponents in binary, sorts all powers $P_j^{2^s}$ and counts rejected choices of each bit. Both exact counters group products by a first rejection, using different generators and merge rules. For every stored row, the binary count strictly below the product plus one agreed with the inclusive main count.
* [tables.py](code/tables.py) recomputed the full table with the default cap, including $n=10^8$. The 608-bit endpoint and rank $73\,892\,240\,972\,264$ were also obtained with `--cap 1600000`. The binary check used a maximum of 2,500,000 retained entries. Smaller caps trade speed for space. The CSV includes selected indices only. The first three columns are exact integers. Decimal columns can differ in their final places across math libraries.

For the actual byte comparisons the OEIS files downloaded on 14 December 2026 matched these SHA-256 digests. To repeat, place the files in one directory and run `python3 tests/check.py --oeis /path/to/directory`. A later edit or different line endings can change a digest.

| OEIS file | Data rows | SHA-256 |
| --- | ---: | --- |
| [b129912.txt](https://oeis.org/A129912/b129912.txt) | 10,000 | `0f31ebd4a62e128866f2402bb8daa205f090ba90034289ca2b5603dc6d6c1a04` |
| [b363457.txt](https://oeis.org/A363457/b363457.txt) | 10,000 | `9ad4dcbee6395a9137ae5dc4409c8c5b360c600bfb1ce11b4e4769957935f97e` |
| [b025487.txt](https://oeis.org/A025487/b025487.txt) | 10,001 | `1b51670aaec584e3a01dee8e82d7d777e83852ae01b39fa9ab3f1b674575d86b` |

## Algebra and floating-point checks

```sh
python3 tests/coefficients.py
python3 tests/artifacts.py
python3 code/tables.py --estimates
```

[coefficients.py](tests/coefficients.py) uses fractions to integrate the Gaussian expansion symbolically through weight three, and checks the first two nonconstant coefficients of the logarithmic ratio by polynomial identities. The variables in the second check have degree at most two each. Three distinct evaluation points per variable therefore suffice. These checks cover the constants in the expansions. They do not bound analytic remainders.

[saddle.py](code/saddle.py) solves $\log R_2(T)=\log n$ and then evaluates $\log R_\infty(T)$ at that same threshold. It computes the scaled cumulants directly for Bernoulli and geometric laws. The raw estimate drops $B$ from both calculations. Each relative error is the corresponding estimate divided by the exact rank, minus one. The scaled excess is $D(n)$ of Section 8.

For $x=t\log P_j$, summation includes the first term with $x\ge H=54+\max(0,-2\log t)$. The later contributions through order four are bounded in absolute value by a constant times $(1+x^4)e^{-x}$ per term. Spacing is at least $t\log 2$, giving a tail of order $(1+H^4)e^{-H}(1+1/t)$ by integral comparison. Floating-point roundoff and the finite accuracy of the asymptotic equivalent preclude treating these estimates as certified intervals.

The checks compare the direct cumulants with the unrestricted difference at parameters $t$ and $2t$, test both root residuals, and increase the cutoff constant. [artifacts.py](tests/artifacts.py) recomputes every row in [estimates.csv](results/estimates.csv) with 75 in place of 54, checks all seven printed rows against [ranks.csv](results/ranks.csv), and compares the 38 displayed formulas in both papers. For $n=10^8$ the observed relative error changes from about 0.764% to 0.0232% on including $B$.

## Typesetting

The PDFs were built using Tectonic 0.17.0. The Chinese source uses Songti SC and PingFang SC when available, with Fandol fallbacks. Font substitutions may affect pagination.

```sh
cd paper
tectonic -o ../output/pdf primorial-ranks.tex
tectonic -o ../output/pdf primorial-ranks-zh.tex
```
