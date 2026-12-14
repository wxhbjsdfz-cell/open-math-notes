# 本原勾股四元组的定位 · Addresses in the PPQ tree

[中文论文](output/pdf/address-zh.pdf) · [English paper](output/pdf/address.pdf) · [Lean 定理](formal/) · [源文件](paper/) · [验证记录](VERIFICATION.md)

[《Integers》20 (2020) A73 第 23 页的公开问题 2](https://math.colgate.edu/~integers/u73/u73.pdf#page=23)要求定位给定本原勾股四元组在作者的树上出现在哪里。本文使用 [Rushall、Guttierez 和 McCarty 的原树](https://math.colgate.edu/~integers/u73/u73.pdf#page=16)，保留其七个矩阵标号及代表元的坐标顺序。逆矩阵降高的思想来自原文。

**输入顺序是高度在前**。输入整数 $(h,x,y,z)$，要求 $h^2=x^2+y^2+z^2$ 且四项最大公因数为一。符号和三条边的排列不影响所在的等价类。根为 $(1,0,0,1)$。编号是本文加上的约定，从零开始，先按深度，同一层按 $0,2,3,4,23,24,34$ 的标号顺序排列。

## 试算

在本目录使用 Python 3.10 或以上版本，无第三方依赖。

```sh
python3 code/address.py find 25 16 12 15 --plain
python3 code/address.py seek 9
python3 code/address.py read 0 2 0
python3 code/address.py count 8
```

前三条命令分别从四元组、编号和路径出发，都找到同一个点。原树选择 $(25,12,16,15)$，偶数边顺序与输入相反。

| 层 | 从根到此的标号 | 原树代表元 | 全树编号 |
| ---: | --- | --- | ---: |
| 0 | 空 | $(1,0,0,1)$ | 0 |
| 1 | `0` | $(3,2,2,1)$ | 1 |
| 2 | `0 2` | $(7,6,2,3)$ | 3 |
| 3 | `0 2 0` | $(25,12,16,15)$ | 9 |

`find` 默认用压缩路径，并在返回前独立解码。`--plain` 还展开路径并计算编号，命令行对这个附加选项限制为 5,000 步。要处理十进制文本长度超过解释器限制的整数，请直接用 Python 函数。下面的程序无需展开路径。

```sh
PYTHONPATH=code python3 - <<'PY'
from ppq import Block, locate, decode
j = 10**1000
q = (2*j*j + 2*j + 1, 2*j*j + 2*j, 0, 2*j + 1)
a = locate(q)
assert a.depth == 2*j
assert a.blocks == (Block((0,), 1), Block((24,), 1), Block((2, 24), j-1))
assert decode(a.blocks) == q
print(len(a.blocks))
PY
```

## What is proved

* The inverse returns the ordered representative in the published tree and its unique address. A one-bit correction resolves the orientation of the two even legs. The correspondence with the rules and the overlap at $(3,2,2,1)$ are explained in Sections 2–3.
* Using blocks of one or two labels with repetition counts, encoding and decoding each take $O(1+\log h)$ big-integer operations. The worst-case bit length of the description is optimal in order. A plain word or a global index can require order $\sqrt h$ bits.
* At depth $k$ the minimum height is $1+\lfloor(k+1)^2/2\rfloor$. The maximum satisfies $U_0=1$, $U_1=3$, $U_{k+2}=4U_{k+1}-U_k$. Each occurs exactly once.
* The address language has 16 live states. With $P_k$ the Pell numbers, the width at depth $k\ge1$ is $(5^{k-1}+P_k+b_k)/2$, where $b_k=0$ at odd depths and $b_k=3^{k/2-1}$ at even depths. Section 8 also gives all suffix counts. Rank and unrank take $O(1+k)$ integer operations.

## Files

| Entry | Purpose |
| --- | --- |
| [ppq.py](code/ppq.py) | Integer descent, orientation, compression, forward evaluation and decoding |
| [rank.py](code/rank.py) | Suffix counts, widths, zero-based rank and unrank |
| [address.py](code/address.py) | Command-line interface |
| [States](results/states.csv) · [Levels](results/levels.csv) | Transition table and exact counts through depth 100 |
| [Formal proof map](formal/README.md) | Statements checked by the Lean kernel and their scope |
| [Verification](VERIFICATION.md) | Comparison with the source, independent tests and build commands |

The [separate construction for arbitrary tuple lengths](../OPG-Pythagorean/) uses its own representative convention and addresses the quintuple request in Open Problem 1. Here the target is specifically the tree in Open Problem 2.

Generated with OpenAI Codex · 15 December 2026. Research preprint without peer review. No claim of priority.
