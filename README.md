# Open math notes · 公开数学问题研究

每个目录包含一道原题、完整数学证明、中英文论文、源文件和复现代码。各题的验证说明列明形式证明的范围、计算检验和已知文献。

| 问题 | 结论 | 论文和核验 |
| --- | --- | --- |
| [A342729](A342729/) · [原题](https://oeis.org/A342729) | 在 $i-1$ 进制中，自数的自然密度为 **3/20**。给出任意不大于 $-2$ 的整数底数的精确分类。 | [中文](A342729/output/pdf/self-numbers-zh.pdf) · [English](A342729/output/pdf/self-numbers.pdf) · [Lean](A342729/formal/SelfNumbers.lean) · [代码](A342729/code/self_numbers.py) |
| [A363457](A363457/) · [原题](https://oeis.org/A363457) | 互异素数阶乘乘积的排名满足 $\log a(n)\sim\sqrt{2}\log n$，且 $a(n)/n^{\sqrt{2}}\to\infty$。固定幂律猜测不成立。 | [中文](A363457/output/pdf/primorial-ranks-zh.pdf) · [English](A363457/output/pdf/primorial-ranks.pdf) · [精确算法](A363457/code/primorial.py) · [数据](A363457/results/ranks.csv) |
| [MO 516096](MO-516096/) · [原题](https://mathoverflow.net/q/516096) · [A137550](https://oeis.org/A137550) | 证明递推三角形的对角元对所有长度都等于合法排列数。给出到受限词的双射及记录项数的正态极限。 | [中文](MO-516096/output/pdf/triangle-zh.pdf) · [English](MO-516096/output/pdf/triangle.pdf) · [Lean](MO-516096/formal/) · [双射](MO-516096/code/bijection.py) · [计数](MO-516096/code/triangle.py) |
| [本原勾股数组树](OPG-Pythagorean/) · [原题](https://www.openproblemgarden.org/op/primitive_pythagorean_n_tuple_tree) | 给出任意长度的有限整数矩阵构造，可按节点选择矩阵。证明所需跨轨道边数的精确下界，并处理无条件分支的限制。 | [中文](OPG-Pythagorean/output/pdf/trees-zh.pdf) · [English](OPG-Pythagorean/output/pdf/trees.pdf) · [五元组 Lean](OPG-Pythagorean/formal/) · [生成树](OPG-Pythagorean/code/tree.py) · [证书](OPG-Pythagorean/results/) |
| [四元组定位](INTEGERS-A73-P2/) · [原题 2](https://math.colgate.edu/~integers/u73/u73.pdf#page=23) | 恢复原树的有序代表元和唯一路径。压缩定位与解码只需 $O(1+\log h)$ 次整数运算。给出每层宽度、最高点与最低点，以及编号和逆查算法。 | [中文](INTEGERS-A73-P2/output/pdf/address-zh.pdf) · [English](INTEGERS-A73-P2/output/pdf/address.pdf) · [Lean](INTEGERS-A73-P2/formal/) · [定位程序](INTEGERS-A73-P2/code/address.py) · [表格](INTEGERS-A73-P2/results/) |

## 一条命令复现 · Reproduce the checks

在仓库根目录使用 Python 3.10 或以上版本。默认运行五题的基础检验，无需安装第三方 Python 包，也不下载数据。

```sh
python3 verify.py
```

若要复算到第 $10^8$ 项的选定排名、穷举长度 10 的排列和词、检查全部 26 组矩阵证书，并重新编译和重放四组 Lean 证明，使用以下命令。完整检查耗时较长。`--lean` 需要 POSIX shell 和 Lean 4.33.1，去掉该选项即可只做计算检验。

```sh
python3 verify.py --full --lean
```

[verify.py](verify.py) runs the per-problem checks and stops on a nonzero status. Use `--full` for the larger Python tests and `--lean` for compilation and fresh kernel replay. To compare with the original OEIS files as well, add `--oeis DIR` pointing to a directory with [b342729.txt](https://oeis.org/A342729/b342729.txt), [b129912.txt](https://oeis.org/A129912/b129912.txt), [b025487.txt](https://oeis.org/A025487/b025487.txt), [b363457.txt](https://oeis.org/A363457/b363457.txt) and [b137550.txt](https://oeis.org/A137550/b137550.txt). These five reference files contained 40,026 data rows when checked. A later revision of a reference file can change its digest.

## Reading the results

Each folder contains a standalone preprint in Chinese and English, editable TeX, reproducible code, and a verification note. Lean 4 proofs cover the density in A342729, both counting conjectures in MO-516096, two quintuple descent theorems in OPG-Pythagorean, and the locator, height extrema, count formulas and jump lemmas in INTEGERS-A73-P2. Computational checks are distinguished from proofs. The original questions and tables are credited to their sources.

Generated with OpenAI Codex · 14–15 December 2026. These are public research preprints without peer review. No claim of historical priority or endorsement by OEIS, MathOverflow or Open Problem Garden is made. Corrections and references to earlier solutions are welcome.
