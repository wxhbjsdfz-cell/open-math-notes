# MathOverflow 516096 in Lean 4

[Original question](https://mathoverflow.net/q/516096) · [Direct proof in Chinese and English](DIRECT.md) · [Paper](../output/pdf/triangle.pdf)

The first checked statement is `Barred.MO516096` in [Answer.lean](Answer.lean). For every positive length and any integer-valued array satisfying the posted rules, the list of objects

1. has no duplicates,
2. contains a list of integers exactly when it is a permutation of $1,\ldots,n$ satisfying the five-position witness condition, and
3. has length equal to the requested diagonal entry.

`triangle_T` constructs a solution of the recurrence. `T_step` proves the identity with the subtracted entry moved to the left, so the result of the ordinary integer subtraction in the original equation is nonnegative. `diagonal` covers the empty permutation too, taking $T(0,0)=1$.

The second statement `Barred.A137550` in [Words.lean](Words.lean) proves Callan's counting conjecture for every length, including zero. The two enumerations come from different definitions. The word list has no duplicates and contains exactly the words with the coordinate bounds and the two positive-letter conditions. Its length equals the length of the permutation list.

## Check the proof

Use Lean 4.33.1 with the standard library. There is no Mathlib or external data dependency. With that toolchain available, run from this directory.

```sh
sh verify.sh
sh verify.sh --replay
```

The script compiles the five files with warnings treated as errors in a fresh temporary directory. The second command additionally replays each module with `leanchecker --fresh`. The axiom check allows only `propext`, `Classical.choice` and `Quot.sound`. No enumeration bound occurs in the argument.

## Correspondence with the mathematical statement

| File | Main declarations | Content |
| --- | --- | --- |
| [Pattern.lean](Pattern.lean) | `Avoid`, `good_zero`, `avoid_insert` | Quantify over arbitrary lists separating $a,b,c$ with $b<c<a$. Inside the list between $b,c$, require $d,e$ in that order with $a<e<d$. Reduce to the prefix maximum and prove the active gap criterion. |
| [History.lean](History.lean) | `H_last`, `H_first`, `B_difference`, `D_step`, `T_step` | Count continuations of an abstract state. Separate the oldest secondary group and use the discrete difference identity from the [direct derivation](DIRECT.md). |
| [Profiles.lean](Profiles.lean) | `actual_eq`, `profile_moves` | Scan the suffix from right to left. The list of states reached by inserting in all active gaps agrees with the abstract list, retaining multiplicities. |
| [Answer.lean](Answer.lean) | `gen_complete`, `nodup_gen`, `count_gen`, `mem_objects`, `triangle_T`, `MO516096` | Insert $n,n-1,\ldots,1$ into all gaps. Prove completeness and uniqueness, then count the sublist satisfying `Avoid`. Prove uniqueness of the triangle on $1\le k\le n$. |
| [Words.lean](Words.lean) | `Follows`, `Callan`, `column_mem`, `triangle_C`, `A137550` | Read words from the right, prove the sentinel interpretation of the columns, verify the original integer recurrence and identify the two cardinalities. |

The extra argument after the gap rule is independent of the paper's passage through restricted words. This formalization covers both unweighted counting questions. The specific bijection with Callan words, refinement by records, generating function, and analytic limit results are mathematical proofs in the paper and are outside these Lean statements.
