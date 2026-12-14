# A direct proof of the triangle · 递推式的直接证明

[中文推导](#中文推导) · [English derivation](#english-derivation) · [Lean statements](Answer.lean)

## 中文推导

这里给出论文第 2 节之后的另一条证明路线。把间隙分组后，可以直接得到 [MathOverflow 516096](https://mathoverflow.net/q/516096) 中的递推式。整条证明使用非负整数加法。读者可以对照 [History.lean](History.lean) 中的同名定义。

### 一个额外的组

把第一组大小为 $a+1$、后续组大小依次为 $b_1,\ldots,b_k$ 的状态记为 $(a,[b_1,\ldots,b_k])$。第一组中的首个间隙代表最前插入，因此单独留出。空排列的状态是 $(0,[])$。记 $H_n(s)$ 为从状态 $s$ 再插入 $n$ 次的方案数，$A(n)=H_n(0,[])$。

设 $X(i)$ 是某个状态再走 $i$ 步的方案数，记 $(EX)(i)=X(i+1)$。在所有组的最右侧再附加大小为 $r$ 的组，新的方案数记为 $U_n(r,X)$。则

$$
U_0(r,X)=X(0),\qquad
U_{n+1}(r,X)=U_n(r,EX)+\sum_{h=1}^r U_n(h,X).
$$

若下一步不动最后一组，则它可以是原来状态的任一操作。对这些操作产生的后继状态，方案数之和恰好是 $EX$。从定义归纳可知 $U_n$ 对这些序列可加，所以可以先求和再附加最后一组。若下一步使用最后一组，则其新大小可取 $1$ 到 $r$ 中的任一值。这说明上式确实统计了全部操作，且没有重复。

### 离散差分

对任意序列 $X$ 定义

$$
B_0(a,X)=X(0),\qquad
B_{n+1}(a,X)=B_n(a+1,X)+\sum_{h=1}^a U_n(h,X).
$$

当 $X=A$ 时，$B_n(a,A)=H_n(a,[])$。第一项表示在最前面插入，求和项表示首次分裂。这一步使第一组恢复为大小一，并新增一个最右组。特别地，$A(n+1)=B_n(1,A)$。

记 $\Delta B_n(a,X)=B_n(a+1,X)-B_n(a,X)$。由上式在相邻两点作差，

$$
\Delta B_{n+1}(a,X)=\Delta B_n(a+1,X)+U_n(a+1,X).
$$

现在对 $n$ 归纳得到

$$
\Delta B_{n+1}(a,X)=B_n(a+1,X)+\Delta B_n(a,EX).
$$

当 $n=0$ 时两边都是 $X(0)$。从 $n$ 推到 $n+1$，把第一条差分式右边的 $\Delta B_{n+1}(a+1,X)$ 用归纳假设替换，并展开 $U_{n+1}(a+1,X)$。其中 $B_n(a+2,X)$ 和求和项合为 $B_{n+1}(a+1,X)$，另两项恰好合为 $\Delta B_{n+1}(a,EX)$。形式证明 `B_difference` 把减数移到等式另一侧。

### 得到原题

令 $D(j,k)=B_k(1,E^j A)$。由于 $B_{n+1}(0,X)=B_n(1,X)$，在上式取 $a=0$，得到

$$
D(j,0)=A(j),\qquad D(j,1)=2A(j),\qquad D(0,k)=A(k+1),
$$

$$
D(j,k+2)+D(j+1,k)=D(j+1,k+1)+2D(j,k+1).
$$

因此对 $1\le b\le n$ 取 $T(n,b)=D(n-b,b-1)$，就满足原题的初值和三角递推式，并有 $T(n,n)=A(n)$。递推式先按行、再按列唯一确定各项，故原题所给三角形的对角元必为合法排列数。

## English derivation

After the insertion rule of Section 2, one can prove the proposed diagonal directly. This argument uses the same definitions as [History.lean](History.lean). Write a state as $(a,[b_1,\ldots,b_k])$, where the first group has size $a+1$, counting the front gap. Let $H_n(s)$ count length-$n$ continuations of state $s$ and write $A(n)=H_n(0,[])$.

### Appending an independent group

Write $(EX)(i)=X(i+1)$. If $X(i)$ counts the continuations of a state in $i$ steps, appending a new rightmost group of size $r$ changes the count to

$$
U_0(r,X)=X(0),\qquad
U_{n+1}(r,X)=U_n(r,EX)+\sum_{h=1}^r U_n(h,X).
$$

An update to the new group retains any size $h$ from one to $r$. All other moves leave it untouched at the end. The original successor states have continuation sequences summing to $EX$. Induction gives additivity of $U_n$ in the sequence, so their contributions sum to $U_n(r,EX)$ even after attaching the extra group.

### Discrete differences

For every sequence $X$ set

$$
B_0(a,X)=X(0),\qquad
B_{n+1}(a,X)=B_n(a+1,X)+\sum_{h=1}^a U_n(h,X).
$$

At $X=A$ this is $H_n(a,[])$. A front insertion increases the first group, while a split resets it to size one and starts a new rightmost group. In particular $A(n+1)=B_n(1,A)$.

Let $\Delta B_n(a,X)=B_n(a+1,X)-B_n(a,X)$. Directly and then by induction we get

$$
\Delta B_{n+1}(a,X)=\Delta B_n(a+1,X)+U_n(a+1,X),
$$

$$
\Delta B_{n+1}(a,X)=B_n(a+1,X)+\Delta B_n(a,EX).
$$

For the second identity the initial case is $X(0)$ on both sides. In the induction step, substitute the induction hypothesis into $\Delta B_{n+1}(a+1,X)$ in the first identity and expand $U_{n+1}(a+1,X)$. The sum combines with $B_n(a+2,X)$ to give $B_{n+1}(a+1,X)$. The other two terms combine to $\Delta B_{n+1}(a,EX)$. The Lean theorem `B_difference` places subtracted terms on the opposite sides of the equality.

### Recovering the triangle

Put $D(j,k)=B_k(1,E^j A)$. Since $B_{n+1}(0,X)=B_n(1,X)$, setting $a=0$ gives

$$
D(j,0)=A(j),\qquad D(j,1)=2A(j),\qquad D(0,k)=A(k+1),
$$

$$
D(j,k+2)+D(j+1,k)=D(j+1,k+1)+2D(j,k+1).
$$

Thus $T(n,b)=D(n-b,b-1)$ for $1\le b\le n$ obeys the initial conditions and recurrence of the question and has $T(n,n)=A(n)$. Induction on the row and then on the column proves uniqueness.
