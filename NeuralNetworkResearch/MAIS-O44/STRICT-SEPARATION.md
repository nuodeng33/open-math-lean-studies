# A strict coherence separation for three planar features

**Theorem (MAIS-O44, part 1).** Take
$$
q=10^{-24},\qquad (m,n,S,\lambda)=(3,2,1-q,q/6).
$$
Both global minimizer sets in [the original problem](https://github.com/Math-for-AI-Safety/MAIS/blob/8f6a4a6fbbdb636935e6b60e216233e4cf0101c7/open-problems/MAIS-O44.md) are nonempty. With its ordered-pair penalty and freely optimized output biases,
$$
\sup_{\arg\min(L+\lambda R)}\mu(W)
\ \le\ \frac{11}{20}\ <\ \frac35\
\le\ \inf_{\arg\min L}\mu(W).
$$
Every regularized minimizer has task loss strictly below the orthogonality price $v=q/3-q^2/4$. The proof uses rational bounds and applies unchanged to every $0<q\le10^{-24}$ with $\lambda=q/6$.

Write $G=W^\top W$, $a_i=G_{ii}$ and $b_i$ for the output biases. Each input is independently uniform on $[0,1]$ with probability $q$ and zero otherwise. A specified singleton active set has probability $qS^2$. A specified two-element active set has probability $q^2S$. Conditional on the active set, its active variables are independent uniforms. Write $u_+=\max(u,0)$.

## A regularized minimizer is close to a scaled equilateral frame

Let $E=L+(q/6)R$. Compare against the equilateral triple with $a_i=4/5$, $G_{ij}=-2/5$ for $i\ne j$ and zero biases. This Gram matrix is positive semidefinite of rank two. On a singleton, the only loss is $(x/5)^2$ for the active input $x$. Every output lies in $[0,1]$ on the entire cube, and the probability of at least two active inputs is at most $3q^2$. The penalty of this triple is $R=24/25$. Its objective $E_{\rm tri}$ therefore satisfies
$$
\frac{3E_{\rm tri}}q\le \frac{3}{25}+\frac{12}{25}+27q
=\frac35+27q <1-\frac{3q}{4}=\frac{3v}{q}.
$$
It suffices to work throughout the sublevel $E\le E_{\rm tri}<q$. The all-zero atom gives $(b_i)_+\le\sqrt{q/S^3}\le2\sqrt q$.

Clip each column norm to one by radial contraction, calling the resulting columns $U_i$. Set $H=U^\top U$, $h_i=H_{ii}=\min(a_i,1)$ and $t=\sum_i h_i$. Contraction gives $R(W)\ge R(U)$. On the singleton with input $x$ at coordinate $i$, if $a_i\le1$ its squared residual is at least $((1-a_i)x-(b_i)_+)_{+}^2$. Its integral is at least $(1-a_i)^2/3-(b_i)_+$, by $(z-d)_+^2\ge z^2-2zd$ for $z,d\ge0$. If $a_i>1$ the lower bound $(1-h_i)^2/3-(b_i)_+$ still holds by nonnegativity. Keeping just these three singleton own-coordinate risks gives
$$
\frac{3E}{q}\ge F(H)-6q-18\sqrt q,\qquad
F(H)=\sum_i(1-h_i)^2+\frac12\sum_{i\ne j} H_{ij}^2 .
$$
Here $1-S^2\le2q$ and $0\le (1-h_i)^2\le1$. Combining both bounds gives $F(H)\le3/5+\varepsilon$ for $\varepsilon=20\sqrt q$.

Put $M=UU^\top$. The identities $\operatorname{tr}M=t$ and $\operatorname{tr}(M^2)=\sum_{ij}H_{ij}^2$ give the following exact sum of squares in dimension two:
$$
F(H)-\frac35
=\frac5{12}\left(t-\frac{12}{5}\right)^2
+\frac12\sum_i (h_i-t/3)^2
+\frac12\left\|M-\frac t2 I_2\right\|_F^2 .
$$
In particular $|t-12/5|\le\sqrt{12\varepsilon/5}$, $|h_i-4/5|\le\sqrt{2\varepsilon}+\sqrt{12\varepsilon/5}/3$, and $\|M-(t/2)I_2\|_{\rm op}\le\sqrt{2\varepsilon}$. All three bounds are below $1/1000$. Thus each original squared norm equals $h_i$, since $h_i<1$. In particular there are no dropped columns in this sublevel.

For $s_i=\sum_{j\ne i}H_{ij}^2$ we have
$$
s_i=h_i(t/2-h_i)+U_i^\top(M-(t/2)I_2)U_i .
$$
Using $0.799<h_i<0.801$, $1.1995<t/2<1.2005$ and the preceding operator bound gives $0.316<s_i<0.324$. For distinct $i,j,k$,
$$
H_{ij}^2=(s_i+s_j-s_k)/2<0.166,\qquad
\frac{H_{ij}^2}{h_i h_j}<\frac{0.166}{0.799^2}<\left(\frac{11}{20}\right)^2 .
$$
This proves the regularized coherence bound for the whole sublevel. The same sublevel gives attainment. The weights are bounded, positive biases are bounded, and any $b_i<-3$ can be raised to $-3$ without changing the identically zero output on the cube since $|G_{ij}|\le1$. The sublevel with these clamped biases is nonempty and compact. The objective is continuous there, and every point outside the original sublevel has objective above the trial value. At any minimizer $L\le E\le E_{\rm tri}<v$.

## An unregularized minimizer cannot have coherence at most $3/5$

Take $W=(e_1,-e_1,e_2)$ with zero biases. The first two coordinates each have residual $\min(x_1,x_2)$ and the third is exact. Since the squared minimum of two independent uniforms has mean $1/6$, this network has exactly $L=q^2/3$.

Consider the entire sublevel $L\le q^2/3$. On any specified singleton, each output has conditional mean squared error at most $q/(3S^2)<q$. On the singleton for coordinate $i$, choose one point each in $[1/4,3/8]$ and $[3/4,7/8]$ at which the absolute own-coordinate prediction error is at most $\sqrt{8q}<3\sqrt q$. Such points exist by integration over each interval of length $1/8$. Both predictions are positive, so the ReLU agrees with $a_i x+b_i$ there. Subtraction at the two points, at distance at least $3/8$, gives
$$
|a_i-1|\le16\sqrt q,\qquad |b_i|\le20\sqrt q .
$$
These inequalities also establish attainment of the unregularized minimum by continuity on the nonempty compact sublevel. Hereafter all three columns have positive norm.

Let $c_{ij}=G_{ij}/\sqrt{a_i a_j}$ be the signed inner products of their unit directions and $d_{ij}=(-c_{ij})_+$. If $G_{ij}\ge0$, then on the singleton for $j$ with input $x\ge1/2$, output $i$ is at least $(G_{ij}/2-20\sqrt q)_+$. Its conditional mean squared error is below $q$, so $G_{ij}<44\sqrt q$. Consequently $(c_{ij})_+\le50\sqrt q$ for all distinct $i,j$.

On the active pair $\{i,j\}$, consider first $c_{ij}<0$. Compare output $i$ to $(x_i-d_{ij}x_j)_+$. Their pointwise difference is bounded by $60\sqrt q$. Indeed, $|a_i-1|\le16\sqrt q$, $|\sqrt{a_i a_j}-1|\le16\sqrt q$, $0\le d_{ij}\le1$, $|b_i|\le20\sqrt q$, and ReLU is 1-Lipschitz. The comparison residual is in $[0,1]$. Thus the actual conditional squared error in this row is at least the comparison mean squared error minus $120\sqrt q$. For $0\le d\le1$, the latter mean squared error is
$$
J(d)=\int_0^1\int_0^1\min(x,dy)^2\,dx\,dy
=\frac{d^2}{3}-\frac{d^3}{6}.
$$
For $c_{ij}\ge0$, $J(d_{ij})=0$ and the same lower bound follows by nonnegativity. Summing the two active rows on each of the three possible pairs gives
$$
\frac{L}{q^2}\ge S\left(\sum_{i\ne j}J(d_{ij})-720\sqrt q\right).
$$
For the three unit directions in the plane, their $2\times2$ frame matrix has trace $3$, so the sum of its squared eigenvalues is at least $9/2$. Removing the three unit diagonal contributions gives $\sum_{i\ne j}c_{ij}^2\ge3/2$. Removing the positive entries loses at most $6(50\sqrt q)^2$. If $\mu(W)\le3/5$, then $J(d_{ij})\ge (7/30)d_{ij}^2$, and consequently
$$
\frac{L}{q^2}\ \ge\
(1-q)\left[\frac7{30}\left(\frac32-15000q\right)-720\sqrt q\right]
>\frac13 .
$$
The strict inequality holds already by inserting $q=10^{-24}$, for which the bracket exceeds $0.3499999992$, and the lower bound only improves as $q$ decreases. This contradicts the trial network's sublevel. Hence every unregularized minimizer has coherence greater than $3/5$, proving the theorem.

The comparison uses two different input events. At penalty $q/6$, reconstruction of singleton inputs and the interference term force nearly equal column lengths and a nearly scalar frame matrix. In three planar columns these conditions control every pair. Without the penalty, the antipodal competitor reconstructs every singleton exactly. Its loss on pairs is small enough to exclude all frames of coherence at most $3/5$. The five-feature map in part 2 is a separate question.
