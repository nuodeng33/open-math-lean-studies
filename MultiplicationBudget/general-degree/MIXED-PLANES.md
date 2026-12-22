# Uniform two-coordinate exteriors in all three budgets

For $(m,n)=(6,32),(7,44),(8,56)$ use ordinary centered monic
coefficients, $\beta=Y_{n-3}\ne0$ and arbitrary readouts in
$\langle1,X,X^2,X^4\rangle$. Put $D=n/2-3$ and

$$
 b=|\beta|^{2/3},\qquad
 e_k=|Y_{n-2k}|^{1/k},\qquad
 t_k=|Y_{n-3-2k}/\beta|^{1/k}\quad(1\le k\le D).
$$

Both lists have the same length because their final indices are
6 and 3 respectively. The entries and $b$ all scale with weight two.

**Theorem.** Choose **any** $1\le k\le D$ and $j=1$ or 2. Let
$$
 L=\max(e_k,t_j),\qquad
 R=\max(b,\max_{i\ne k} e_i,\max_{i\ne j} t_i).
$$
If $L\ge C_j R$, the target has a regular real program in each
indicated history at its own budget.

| Odd row | $C_j$ | 32 | 44 | 56 |
|---|---:|---|---|---|
| $n-5$ | $2^{192}$ | A, B and C | sole dominant | 39 |
| $n-7$ | $2^{344}$ | B | sole dominant | 39 |

In particular **every** plane obtained by fixing all other rows,
including $\beta\ne0$, has bounded missing set. This is stronger
than the tail property of individual lines, which can leave an
unbounded curved gap. The constants are sufficient bounds only.
The proof combines two already verified inverses in different scales.
It requires no continuation or new search.

### Proof

Use $\delta_1=2^{-74}$ and $\delta_2=2^{-118}$. In the first case
$e_k\ge\delta_j L$, scale the polynomial by $\sqrt{e_k}$ to put
the selected even coefficient at sign one. Every other active
even entry is bounded by $(R/e_k)^i\le R/e_k$. The third drop
is bounded by $(R/e_k)^{3/2}$. All remaining active odd entries
except the selected one have the additional factor $(R/e_k)^i$.
The selected odd entry has size at most
$$
             (R/L)^{3/2}\delta_j^{-3/2-j}.
$$
For $j=1,2$ this is at most $2^{-103}$ in both cases. Also
$R/e_k\le2^{-118}$. The inverse at the ordinary even axis in
[ALL-LINES §1](ALL-LINES.md) applies.

Otherwise $t_j=L$. For the fifth drop use the real center $a$
from [THIRD-DROP (3)](THIRD-DROP.md) with $1/2<|a|<10$.
For the seventh use [SEVENTH-DROP (4)](SEVENTH-DROP.md) with
$1/32<|a|<8$, choosing its sign to match $Y_{n-7}/\beta$.
Choose nonzero real $\lambda$ satisfying
$$
   \lambda^j=\frac{\beta}{aY_{n-3-2j}},\qquad c=\frac{\beta}{a}.
$$
Use [SIGNED-SCALES (1)](SIGNED-SCALES.md) with drop **three**
and these $\lambda,c$. The transformed third and selected odd
rows are exactly $a,1$. We have $|\lambda|\le B_j/L$ with
$B_1=2,\ B_2=32$. All even entries are bounded by
$(B_j\delta_j)^i$ and the other active odd entries by
$10(B_jR/L)^i$. In particular these fit within $2^{-70}$
or $2^{-112}$ respectively. The scaled map parameter satisfies
$$
       |\lambda^3c^2|\le B_j^5(R/L)^3 ,
$$
within $2^{-126}$ or $2^{-170}$ as required. Use the regular
inverse in that box. Negative $\lambda$ is permitted by the
signed polynomial identity. Both scalings are invertible and all
four omitted readouts are restored freely. This proves the claim.
For $j=2$ both choices of $\lambda$ work in the second case.

### Consequences for joint gaps

Let $e^{(1)}\ge e^{(2)}$ be the largest two even heights counted
with multiplicity, and $T=\max(t_1,t_2)$. Any target missed in
closure by the **whole** budget satisfies
$$
 \max(e^{(1)},T)
 <2^{344}\max\{b,e^{(2)},\min(t_1,t_2),\max_{i\ge3}t_i\}.
$$
Indeed choose the maximizing even and the maximizing one of the
two odd heights. There is also the stronger indexed test in the
table for each pair. A real gap escaping at $\beta=1$ cannot be
supported solely by one even height and a single one of the first
two normalized odd heights. This holds for arbitrary rates of
escape, even in the presence of cancellations in the programs.

At $\beta=0$ use [the separate closure theorem](THIRD-DROP.md).
The two-scale argument does not determine the bounded interiors
or the transitions with several competing heights. It gives no
implication between the existence of gaps at different budgets.

### What the three A arcs add

At $(n,k,j)=(32,1,1)$, [A-ALL-ANGLES](A-ALL-ANGLES.md) gives
something additional. All projective directions, including where
the even coefficient dominates, have **regular limiting inverses
in the same odd scaling** with $q=1$. The elementary two-scale
proof does not yield that assertion. On a fixed nonvertical
direction as $R/L\to0$, the ordinary even-axis normalization of
an inverse from these arcs has odd input entries tending to zero.
Indeed each such entry of weight $w$ is
$O(|\beta|L^{(w-3)/2})$ before ordinary normalization. Its normalized
size is $O(|\beta|L^{-3/2})$ since $e_1$ is then comparable to $L$.
Every limiting even-axis inverse of this type is singular in the
ordinary chart. There are only ten odd input variables and fourteen
odd active rows whose even-input derivatives vanish at an all-even
point. In contrast the ordinary even-axis inverse in ALL-LINES
can be taken in a compact neighborhood of a regular preimage.
The two types of normalized inverse therefore separate on every
closed sector bounded away from the vertical direction at infinity.
For separation of the actual third spaces in **every** direction,
including the vertical, see the additional estimates in
[A-ALL-ANGLES §6](A-ALL-ANGLES.md).
