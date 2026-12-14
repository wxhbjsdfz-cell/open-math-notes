# 本原勾股数组树 · Finite matrix trees for primitive Pythagorean tuples

[中文论文](output/pdf/trees-zh.pdf) · [English paper](output/pdf/trees.pdf) · [LaTeX](paper/) · [Python](code/tree.py) · [五元组 Lean 证明](formal/Five.lean) · [矩阵证书](results/catalog.jsonl) · [复核说明](VERIFICATION.md)

[Open Problem Garden 原题](https://www.openproblemgarden.org/op/primitive_pythagorean_n_tuple_tree)要求用线性变换生成本原勾股 $n$ 元组的树。[Rushall、Guttierez 与 McCarty 的论文](https://math.colgate.edu/~integers/u73/u73.pdf)第 23 页也提出了五元组的情形。这里 $n$ 包含最后的斜边，$n\ge3$。

$$
x_1^2+\cdots+x_{n-1}^2=t^2,\qquad \gcd(x_1,\ldots,x_{n-1},t)=1.
$$

**按节点选择矩阵，可以做到。** 对每个 $n$，算法给出一个根和有限个整数矩阵。每条边都是一次矩阵乘法，无需除以公因数。按直角边非增序选代表，可要求分量全正，也可允许零。每个合法节点都恰有一条回到根的路径。要保留边的全部排列或符号，可以把同一代表元的其他排列和符号作为叶节点。

**若保留全部直角边顺序，并且在每个节点无条件使用同一组矩阵，就做不到。** 这里直接使用输出，所有矩阵词都须给出互不相同的正本原元组。论文定理 4 解释了这一限制。经典三元组树采用的奇偶代表元不满足这组前提。

**最少需要多少条改变二次型尺度的边？** 设 $J=\operatorname{diag}(1,\ldots,1,-1)$。在使用 $M^\mathsf{T}JM=cJ$、$c>0$ 的整数矩阵树中，必须取 $c>1$ 的边数的最小值等于 [A005134](https://oeis.org/A005134) 在下标 $n-2$ 的值减一。构造达到此下界。例如 $n=10$ 时，两个轨道之间只用一条乘数为四的边。

## 五元组实例

将四条直角边排成 $a\ge b\ge c\ge d>0$。依次尝试 $(a,b,c,d)$、$(a,b,d,c)$、$(a,b,-d,c)$ 和 $(b,c,d,a)$。若当前排列为 $(i,j,k,l)$，计算 $m=i+j+k-t$。取第一次满足 $m>0$ 且前三项中任意两项之和都不等于 $t$ 的试法。父节点由 $(i-m,j-m,k-m,l,t-m)$ 的前四项取绝对值、降序排列得到。

这四次试法覆盖每个非根节点。一条例子是

$$
(1,1,1,1,2)\longrightarrow(4,2,2,1,5)\longrightarrow(8,3,2,2,9).
$$

[Lean 4](formal/) 验证了五元组的两种约定，包括递降、本原性和唯一路径。任意维数的构造、最优性及无条件分支的障碍见中英文论文的书面证明。

## 使用方法

在本目录下运行。Python 3.10 或更新版即可，无需第三方包。每个元组的高度放在最后。

```sh
python3 code/tree.py children 1 1 1 1 2
python3 code/tree.py path 8 3 2 2 9
python3 code/tree.py parent 5 4 2 2 7
python3 code/tree.py --mode closed data 10
python3 code/tree.py --mode shift root 12
python3 code/tree.py --order ordered path 3 4 5
python3 code/tree.py --mode closed --order signed path -2 0 2 1 -3
```

| 选项 | 含义 |
| --- | --- |
| `--mode positive` | 直接构造严格正分量树，默认值。已随附长度 3 至 10 的证书。 |
| `--mode closed` | 允许零直角边。已随附长度 3 至 20 的证书。 |
| `--mode shift` | 将允许零的树换标为正分量树。长度较大时建议优先使用，根和路径可能与直接构造不同。 |
| `--order canonical` | 非增序代表元，默认值。 |
| `--order ordered` | 保留不同的直角边顺序。 |
| `--order signed` | 允许顺序和所有独立的正负号，包括最后一个分量的符号。 |

`parent` 同时给出从父节点指向当前点的整数矩阵。`data` 输出的是递降矩阵、终点之间的正向连接以及换标用的矩阵。对任意固定长度的终止证明不保证高维计算很快。矩阵搜索、格等距判定及逐个生成子节点的代价都会随维数上升。

## Summary

For every length, the paper constructs a finite list of integral similitudes, local tests, and a unique root. A direct construction treats strictly positive tuples and another admits zero legs. A transfer between them gives infinitely many conditional trees already for triples. Integer isometries suffice on all but a provably minimum number of links. A separate obstruction applies to a fixed list used unconditionally on **all ordered** positive primitive tuples.

Run `python3 tests/certify.py` to check the finite covers independently, `python3 tests/check.py` for bounded enumeration and edge tests, and `sh formal/verify.sh --replay` for the two quintuple conventions. See [verification and attribution](VERIFICATION.md). This is an AI-generated research preprint, without peer review or a claim of historical priority.
