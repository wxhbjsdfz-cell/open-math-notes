# A bijection for the A137550 triangle · 数列 A137550 的双射与递推三角形

[中文论文](output/pdf/triangle-zh.pdf) · [English paper](output/pdf/triangle.pdf) · [TeX](paper/) · [Lean](formal/) · [第二种证明](formal/DIRECT.md) · [复现与文献核对](VERIFICATION.md) · [Code](code/) · [Tables](results/)

**[MathOverflow 516096](https://mathoverflow.net/q/516096) 的答案是肯定的。** 在一个排列中，若每个 $312$ 都能在后两项之间插入两项补成 $31542$，则称它合法。这里的两项取自排列本身，须依次递减并且都大于三元组中的最大值。长度为 $n$ 的合法排列数就是题中三角形的对角元 $T(n,n)$。该等式对所有 $n\ge 1$ 成立，约定空排列计数为一。

证明的关键是把每次插入新最小值的过程，变成 [OEIS A137550](https://oeis.org/A137550) 上 Callan 猜想中的词。排列里一项若超过左侧所有项，就称为记录项。**记录项数恰等于词中零的个数。** 将一个额外字母放在词末，就可以逐列解释三角形中的每个数。主问题的证明只需读论文第 1 至 4 节。

For permutations avoiding $31\bar{5}\bar{4}2$, the proposed recurrence holds at every length. The constructive bijection also establishes Callan's word conjecture. The paper derives the bivariate ordinary generating function and shows that the number with exactly $k$ nonrecords is a polynomial of degree $2k$ in $n$.

For the total $a_n$ put $z_n e^{z_n/2}=n$ with $z_n>0$. Sections 6–9 give a multiplicative asymptotic, the ratio $a_n/a_{n-1}\sim n/z_n$ and a normal limit for the number of records, with centering $n/z_n$ and variance asymptotic to $n/(z_n(z_n+2))$.

## Lean 4 形式证明

[整数三角形定理](formal/Answer.lean)从原始排列条件证明原题结论，对任意满足指定递推式的整数数组都成立。[词计数定理](formal/Words.lean)从词的坐标上界和正字母条件出发，证明了 Callan 的计数猜想，包含长度零。两边的枚举均已证明无重复、无遗漏。

形式化沿用论文第 2 节的间隙判据，之后用[离散差分直接推导递推式](formal/DIRECT.md)。这给出了另一种证明。论文中具体的保统计量双射、生成函数和渐近分析未形式化。

```sh
sh formal/verify.sh --replay
```

Lean 4.33.1 with the standard library suffices. See the [statement guide](formal/README.md) for the scope of each checked theorem.

## 运行示例 · Examples

在本目录运行，只需 Python 3.10 或更新版本的标准库。编号从零开始，按对应词从右至左的字典序排列。

```sh
python3 code/bijection.py word 3 1 5 4 2          # 0 1 0 1 3
python3 code/bijection.py permutation 0 1 0 1 3   # 3 1 5 4 2
python3 code/triangle.py rank 3 1 5 4 2           # 26
python3 code/triangle.py unrank 5 26              # 3 1 5 4 2
python3 code/triangle.py count 25                 # 15412129725384549
python3 code/triangle.py distribution 10
python3 code/triangle.py fixed 1000000000000 3
```

`distribution n` prints counts in order of **increasing nonrecords**, the reverse of the records table in Section 9. `fixed n k` counts length-$n$ permutations with $k$ nonrecords using the binomial basis, even when the full triangle would be too large to store.

```sh
python3 tests/check.py
python3 tests/artifacts.py
python3 tests/exhaustive.py --max-n 10
```

The exhaustive test independently scans both sets of candidates, including $10!$ permutations and $10!$ coordinate-bounded words at length ten. It finds 36,714 valid objects on each side at that length. See [verification](VERIFICATION.md) for the exact scope and instructions to reproduce every table.

文献 [Pudwell (2010)](https://doi.org/10.37236/301) 已给出另一种枚举方法。这里要解释的是后来提出的特定递推式和词猜想。以上为未经同行评审的研究预印本，未主张首创性。
