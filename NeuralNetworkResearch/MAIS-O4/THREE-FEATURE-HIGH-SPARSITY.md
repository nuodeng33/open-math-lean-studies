# The three-feature coherence frontier at high sparsity

For the tied ReLU model in [MAIS-O4](https://github.com/Math-for-AI-Safety/MAIS/blob/8f6a4a6fbbdb636935e6b60e216233e4cf0101c7/open-problems/MAIS-O4.md), set $q=1-S$ and abbreviate $P_q(c)=P_{3,2,1-q}(c)$. The exact two-column plateau below $c=1/2$ is given in [the first note](PROOF.md).

Define

$$
h(d)=\frac{2d^2-d^3}{3},\qquad t_c=\sqrt{\frac{1-c}{2}},\qquad
F(t)=\frac{1+2t^2-2t^3-4t^4+8t^6}{3}.
$$

Then the convergence

$$
\frac{P_q(c)}{q^2}\longrightarrow A(c)=\min\left\{\frac38,F(t_c)\right\}
\qquad(q\downarrow0)
$$

is uniform for $1/2\le c\le1$. There is a single interior transition at $c_0=1-2t_0^2\approx0.609976$, where $t_0\in(0,1/2)$ is the unique root in that interval of $16t^4+16t^3+4t^2-4t-1$. Up to permutation, the three off-diagonal entries of the limiting normalized Gram matrices are

| Cap | Limiting entries |
| --- | --- |
| $1/2\le c<c_0$ | $(-1/2,-1/2,-1/2)$ |
| $c_0<c\le1$ | $(-c,-t_c,-t_c)$ |

At $c_0$ these are the two minimizing forms of the leading problem. Every subsequential limit of optimal normalized Gram matrices at that cap is one of the two forms.

## 1. Reduction to the two-active loss

For $c\ge1/2$, three unit columns forming a regular simplex with zero biases reconstruct the zero input and the singleton inputs exactly. All its off-diagonal entries are nonpositive, so each prediction is between zero and its target coordinate. This gives a bound $P_q(c)=O(q^2)$ uniform in $c\in[1/2,1]$. We may use actual minimizers by [the attainment result](ATTAINMENT-AND-PLANAR-JUMPS.md#1-a-common-compact-search-domain).

Write $a_i=\|W_i\|^2$ and $G_{ij}=\langle W_i,W_j\rangle$. On the event that only input $i$ is active, its own row incurs conditional loss

$$
\int_0^1 \bigl[x-(a_i x+b_i)_+\bigr]^2\,dx=O(q).
$$

Indeed the event has probability $q(1-q)^2$, and its contribution is bounded by the full objective. When the integral tends to zero, choose a point in each of $[1/4,1/3]$ and $[2/3,3/4]$ at which the squared error is at most the integral divided by the length of that interval. At both points the affine prediction is eventually positive. The two points remain separated by at least $1/3$, so their residuals imply $a_i\to1$ and $b_i\to0$. The same singleton event gives $\int_0^1 (G_{ji}x+b_j)_+^2\,dx=O(q)$ for $j\ne i$. Since the columns are bounded, every subsequential limit of $G_{ji}$ is nonpositive.

Consider a sequence $q_k\downarrow0$, $c_k\to c\in[1/2,1]$, and associated minimizers. Passing to a subsequence gives limiting unit columns with pairwise nonpositive entries and coherence at most $c$. Put $d_{ij}=-G_{ij}\ge0$ for their limiting entries. When only $i,j$ are active, the limiting squared residual in row $i$ is $\min(x,d_{ij}y)^2$ for independent uniform $x,y$. For $0\le d\le1$,

$$
\int_0^1\!\int_0^1 \min(x,dy)^2\,dx\,dy=\frac{d^2}{3}-\frac{d^3}{6}.
$$

Row $j$ contributes the same integral and the third row contributes zero. Continuity of the conditional two-input integrals along the subsequence, and nonnegativity of the other support contributions, give a lower bound on the limit inferior of $q_k^{-2}P_{q_k}(c_k)$ by $\sum_{i<j}h(d_{ij})$. Conversely, any feasible unit frame with nonpositive off-diagonal entries and zero biases has loss

$$
q^2(1-q)\sum_{i<j}h(d_{ij})+q^3 L_3,\qquad 0\le L_3\le 3.
$$

Thus it suffices to minimize the pair coefficient over the limiting frames.

## 2. Exact optimization of the pair coefficient

Let $w$ be the largest of the three magnitudes and $x,y$ the others. The rank bound gives

$$
D=1-w^2=x^2+y^2+2wxy.
$$

In particular $w\ge1/2$, since $1=w^2+x^2+y^2+2wxy\le3w^2+2w^3$. First fix $w<1$, put $v=xy$, and write $p=x+y=\sqrt{D+2(1-w)v}$. The pair contribution at fixed $w$ is

$$
3\bigl[h(x)+h(y)\bigr]=2D-4wv-p\bigl(D-(1+2w)v\bigr).
$$

Multiplying its derivative in $v$ by $p>0$ gives the convex quadratic in $p$

$$
\frac32\bigl[(1+2w)p^2-D\bigr]-4wp.
$$

Since $0\le v\le p^2/4$, the feasible range is contained in $[\sqrt{D},\sqrt{2(1-w)}]$. At the lower endpoint the quadratic equals $w\sqrt D(3\sqrt D-4)<0$. At the upper endpoint it is negative because

$$
(1/w+3)\sqrt{1-w}\le\frac5{\sqrt2}<\frac{8\sqrt2}{3}.
$$

Convexity bounds it above throughout the interval by the larger of its two endpoint values. Therefore the pair contribution decreases strictly in $v$, and its unique minimum at fixed $w$ is achieved at $x=y=\sqrt{(1-w)/2}$. This value obeys $x=y\le w$. It is feasible in the plane using the columns

$$
\left(\sqrt{\frac{1-w}{2}},\sqrt{\frac{1+w}{2}}\right),\quad
\left(\sqrt{\frac{1-w}{2}},-\sqrt{\frac{1+w}{2}}\right),\quad (-1,0).
$$

At $w=1$ the determinant relation forces $x=y=0$, which is also given by the construction.

Substitute $t=\sqrt{(1-w)/2}$. The objective is $F(t)=h(1-2t^2)+2h(t)$ and the range is $t_c\le t\le1/2$. The derivative and difference from the simplex value factor as

$$
F'(t)=\frac{2t(2t-1)(12t^3+6t^2-t-2)}{3},
\qquad
F(t)-\frac38=\frac{(2t-1)^2(16t^4+16t^3+4t^2-4t-1)}{24}.
$$

On $[0,1/2]$ the cubic in the derivative first decreases and then increases, since its derivative $36t^2+12t-1$ is strictly increasing there and changes sign once. The cubic is negative at zero and positive at $1/2$. Thus $F$ increases to a single interior maximum and then decreases to $F(1/2)=3/8$. Since $F(0)=1/3$, it crosses $3/8$ once on the increasing part, with positive derivative. The minimum on $[t_c,1/2]$ is at an endpoint. This proves the exact envelope, the two minimizing forms and the transverse crossing at $c_0$. Substituting $4416/10000$ and $4417/10000$ into the quartic gives opposite signs and brackets $t_0$.

## 3. Uniform limit and finite-sparsity consequences

The formula for $A(c)$ is continuous. The upper estimate from §1 gives $q^{-2}P_q(c)\le(1-q)A(c)+3q$ for every $c\in[1/2,1]$. If the uniform lower convergence failed, take a violating sequence and pass to subsequences with cap $c_k\to c$, convergent minimizers and a convergent scaled objective. The lower estimate gives a limit at least $A(c)$, contradicting the violation and continuity of $A$. The same argument shows that the normalized Gram limit of any sequence of minimizers with cap $c_k\to c$ must minimize the pair coefficient at $c$.

**An exact finite-$q$ plateau away from the endpoints.** Fix $1/2<a<b<c_0$. For all sufficiently small $q>0$, every minimizer at any cap in $[a,b]$ has coherence strictly less than $a$. Otherwise a violating sequence would have a cap limit in $[a,b]$, while every limiting frame there has coherence $1/2$. Hence every such minimizer is feasible at budget $a$, and $P_q$ is constant on $[a,b]$.

**The coherence required for unconstrained performance tends to one.** For every fixed $c\in[1/2,1)$, $A(c)>A(1)=1/3$. The uniform limit therefore gives $P_q(c)>P_q(1)$ for all sufficiently small $q>0$. By [attainment and right continuity](ATTAINMENT-AND-PLANAR-JUMPS.md#1-a-common-compact-search-domain), $c^*(3,2,1-q)\to1$.

**Endpoint regularity of the limiting frontier.** Put $\Delta=1-c$. For $c\ge c_0$ the limiting coefficient is exactly

$$
A(c)=\frac13+\frac{\Delta}{3}-\frac{\Delta^{3/2}}{3\sqrt2}
      -\frac{\Delta^2}{3}+\frac{\Delta^3}{3}.
$$

The nonzero fractional power rules out a real-analytic extension at $c=1$ for this scaled limit. The endpoint-analytic extension question for the original frontier at a fixed positive $q$ remains open here.
