# Lean proof map · 形式证明范围

From the problem directory run `sh formal/verify.sh --replay`. The script copies just the five source files into a new temporary directory, compiles with warnings as errors, checks all 24 axiom reports and asks `leanchecker --fresh` to replay each module. It uses Lean 4.33.1 with `Init` only. The source files contain no external proof certificates.

## Exact statements

* [Address.lean](Address.lean) defines `PPQ.Vertex` using positive height, nonnegative legs, the null equation, primitivity and the normalized parities (odd height, even, even, odd). `PPQ.Same` allows the residual swap of the even slots. `PPQ.Rule` uses local signs and nonnegative output, with the special root rule. `PPQ.Path` records the most recent mask at the head of the list. In a mask the Boolean fields say which of columns 2, 3, 4 are negated.
* `PPQ.descent` proves that the raw parent is a vertex of smaller height. `PPQ.unique_path` says that two paths ending in the same class have equal endpoints and equal lists. `PPQ.locator` proves that `PPQ.address` returns this very endpoint and list for every normalized vertex. This version uses a fuel parameter bounded by the input height. It aligns the child against the already oriented parent.
* [Depth.lean](Depth.lean) proves the step inequality (8), the lower bound and its sharpness (`depth_bound`, `sharp`), and the unique point attaining it (`rigid`). The polynomial bounds on $2h$ avoid rounding ambiguities. The pair `evenPoint j` and `oddPoint j` denotes the points at depths $2j$ and $2j+1$. The all-zero path gives the upper bound and is the only extremizer (`all_zero`, `maximum`, `max_rec`).
* [States.lean](States.lean) proves local acceptance and the transition equations by integer arithmetic. The 15 nonroot rows of Section 7 use `Fin 15` with index one less than the printed row number. `table` checks that every row contains exactly the allowed letters in order and gives the correct successor views. `move` lifts this check to actual matrix products. The root is handled separately by `first_step`.
* [Counts.lean](Counts.lean) defines `words n p` by branching according to the actual `Rule`. The lists here are in forward order. `distinct` and `paths_at_root` certify that the list at the root is duplicate-free and contains exactly the reversals of the length-$n$ path lists. `identities` checks the finite linear identities (18). `suffix_count` and `width` prove (17) and (19) in doubled integer form. `geom_closed` and `powers3` identify the auxiliary recurrences.
* [Batch.lean](Batch.lean) works with arbitrary permutations of the three slots. `PPQ.Fast.short` proves the ordinary-step contraction. `cut` bounds the number of steps in a batch. `raw_letter` verifies the masks and the absence of a tie correction inside a batch. `prefix_fold`, `tail_fold` and `period_two` cover the folded coordinate and its periodic labels, including a zero remainder. `result` verifies the endpoint and strict contraction $64h_K<33h$.

## Scope

The normalization from an arbitrary signed input, the translation of the authors' printed rules to `Rule`, the equivalence of the two orientation implementations, minimality of the 16 live states, compression format, forward decoding, arithmetic complexity and rank conversions are treated in the paper. No claim is made that Lean verifies Python execution or the entire optimized program.

Lean 从按奇偶性排好位置的四元组出发，证明逐步定位、路径唯一性、两端高度极值、状态转移、层宽、后代数及压缩跳步的核心公式。文献对照、输入标准化、正向压缩解码、最少状态数、复杂度与编号转换见书面证明。Python 和 Lean 都进行了独立的实际运行检验。
