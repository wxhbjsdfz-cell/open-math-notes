# Lean checks for primitive Pythagorean quintuples

[Five.lean](Five.lean) imports only `Init`. With the official Lean 4.33.1 distribution on the path, run

```sh
sh verify.sh --replay
```

The script treats warnings as errors, checks four axiom reports and replays the compiled module in a fresh Lean kernel. Omitting `--replay` skips that last step.

* `Five.Vertex pos x` requires the integer equation, primitivity expressed by every common divisor dividing one, sorted legs and positive time. The last leg must be nonnegative in both cases and strictly positive when `pos = true`.
* `Five.mix_involution` proves the linear move in the paper is its own inverse. `Five.mix_Q` and `Five.mix_prim` prove invariance of the form and preservation of primitivity.
* `Five.pick_guard` proves one of the tests works at every nonroot. `Five.descent` proves the particular function `parent` sends any valid nonroot to a valid lower vertex. Absolute values and the five-comparator sorting network are included.
* `Five.quintuple_tree` proves existence and uniqueness of a simple path to the indicated root. The inductive predicate `Five.Path` contains only the root stop and the chosen parent step. Each listed point has the requisite vertex properties. In particular the theorem covers all heights.

The module does not prove the Python implementation equivalent to the Lean functions. It does not address the arbitrary-dimensional construction, the count of optimal links or the obstruction for unconditional branching.

本文件验证的是五元组的完整父节点规则和路径定理，含严格正分量与允许零两种情况。任意长度的证明见[中文论文](../output/pdf/trees-zh.pdf)。
