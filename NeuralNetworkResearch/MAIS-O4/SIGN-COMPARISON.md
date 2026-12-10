# Centered sign comparison for sparse-uniform ReLU rows

Let $X$ be zero with probability $S$ and uniform on $[0,1]$ with probability $q=1-S$, where $0<S<1$. Put $\mu=q/2$. A row with positive own slope $a$ has conditional risk
$$
Q_a(z)=\mathbb E\!\left[(X-(aX+z)_+)^2\right]
$$
at intercept $z$. Let $Y=X-\mu$. For an independent centered nuisance $Y$, compare the two conditional risks $\mathbb E[Q_a(A+wY)]$ and $\mathbb E[Q_a(A-wY)]$, where $w>0$ and $A$ is fixed.

**Sign comparison.** The negative sign has weakly smaller risk whenever $A\ge-a/2$. The conclusion also holds whenever $A-w(1-\mu)\ge-a$. Under the latter condition, the comparison is strict if the open intervals $(-a,0)$ and $(A-w(1-\mu),A+w(1-\mu))$ intersect.

## A squared-tail comparison

Set
$$
D(t)=\mathbb E[(Y-t)_+^2]-\mathbb E[(-Y-t)_+^2].
$$
The two reflected variables have equal first and second moments. For each $t$, the sum of the squared positive and negative parts of $Y-t$ is $(Y-t)^2$. Comparing the resulting identities for the two reflected variables gives $D(-t)=D(t)$.

For $t\ge0$, the atom in $Y$ contributes nothing to the first expectation, and integrating the two continuous terms gives
$$
D(t)=\frac q3(1-\mu-t)_+^3-S(\mu-t)_+^2-\frac q3(\mu-t)_+^3.
$$
For $0\le t\le\mu$, put $h=\mu-t$. Since $1-\mu-t=S+h$, this simplifies to
$$
D(t)=S^2(qS/3+qh-h^2).
$$
It is positive and nonincreasing in $t$, because $0\le h\le q/2$ and the derivative of the parenthesis with respect to $h$ is $q-2h\ge0$. For $\mu\le t\le1-\mu$ only the first cubic term remains. It decreases to zero. For $t\ge1-\mu$ all terms vanish. Thus $D$ is even, nonnegative, nonincreasing in $|t|$, and strictly positive for $|t|<1-\mu$.

Write $D_w(t)=w^2D(t/w)$. This is the same squared-tail difference for $wY$ and $-wY$, with support in $[-w(1-\mu),w(1-\mu)]$.

## Integration against the row curvature

Direct integration of the atom and the continuous own-input component gives
$$
Q_a(z)=
\begin{cases}
q/3, & z\le-a,\\
q\left[(1-a)^2/3+(a-1)z+z^2+(a+1)z^3/(3a^2)\right], & -a\le z\le0,\\
q(1-a)^2/3+q(a-1)z+z^2, & z\ge0.
\end{cases}
$$
Both the value and first derivative agree at the two joints. The ordinary second derivative jumps by $-2q/a$ at $-a$ and by $2S$ at zero. The third derivative as a signed measure is therefore
$$
\nu_a=-\frac{2q}{a}\delta_{-a}
+\frac{2q(a+1)}{a^2}\mathbf{1}_{(-a,0)}\,dt
+2S\delta_0 .
$$
Integrating the measure from the left, where the row loss is constant, gives
$$
Q_a(z)=q/3+\frac12\int (z-t)_+^2\,d\nu_a(t).
$$
Equivalently, the expression on the right has the same third derivative and agrees with $Q_a$ before the first joint. The integrands are bounded on the support of the signed measure when $z=A\pm wY$, so we may exchange expectation and integration. It follows that
$$
\begin{aligned}
\mathbb E[Q_a(A+wY)]-\mathbb E[Q_a(A-wY)]
&=\frac12\int D_w(t-A)\,d\nu_a(t)\\
&=-\frac qa D_w(-a-A)
  +\frac{q(a+1)}{a^2}\int_{-a}^0 D_w(t-A)\,dt
  +S D_w(-A).
\end{aligned}
$$
If $A\ge-a/2$, then $|t-A|\le|-a-A|$ for every $t\in[-a,0]$. The integral is at least $aD_w(-a-A)$ and dominates the sole negative term. If $A-w(1-\mu)\ge-a$, that negative term instead vanishes by the support bound. The stated intersection condition then gives a strictly positive integral.

The first sufficient condition extends down to $A\ge-a+a/[2(a+1)]$. In the additional range $A<-a/2$, put $d=A+a$. The subinterval $[A-d,A+d]$ is contained in $[-a,0]$, and $D_w(t-A)\ge D_w(d)$ throughout it. Hence the positive integral term is at least $2dq(a+1)D_w(d)/a^2$, which dominates $qD_w(d)/a$ when $d\ge a/[2(a+1)]$.

## Consequence for simplex sign choices

Consider a row score normalized by its own slope,
$$
X+\beta_{\mathrm{cen}}+\sum_j \eta_j u_j(X_j-\mu),
$$
where $u_j>0$, $\eta_j\in\{-1,1\}$, and the partners $X_j$ are independent sparse-uniform inputs. Put $U=\sum_j u_j$. The raw normalized bias after orienting all partners negatively while keeping $\beta_{\mathrm{cen}}$ fixed is $B=\beta_{\mathrm{cen}}+\mu U$. Its smallest possible intercept is $B-U$. The smallest intercept in any other sign pattern is no smaller, since $\mu\le1/2$.

Suppose $B\ge U-1$. Each positive coefficient can then be replaced by its negative at fixed centered bias without increasing the row risk. Indeed, after conditioning on the other partners, the smallest physical intercept after the replacement is $A-w(1-\mu)\ge a(B-U)\ge-a$. This is exactly the sign comparison. If at least one positive coefficient is present and $U-1<B<U$, the improvement is strict. Flip the positive coefficients in any order and consider the last flip, of a magnitude $u_k=w/a>0$. The remaining partners now all have negative signs. When their inputs are near one, the lower endpoint $(A-w(1-\mu))/a$ is near $B-U\in(-1,0)$. The interval in the strict comparison intersects $(-a,0)$ on an event of positive probability, since each remaining partner has a continuous component of positive weight. Earlier replacements do not increase the risk.

At the first planar packing cap, every three-column normalized frame is a simplex up to signs. Switching from the mixed sign orbit to the all-negative orbit preserves all absolute correlations and all column lengths. Changing each raw row bias to preserve its centered value is allowed independently. Whenever the condition $B\ge u+v-1$ holds on every affected row, this switching weakly decreases the tied risk. At the equal-length symmetric triangle, $u=v=1/2$ and the optimized all-negative raw bias has $0<B=\beta_*(S)<1$ by the [all-sparsity equilateral profile](EQUILATERAL-ALL-SPARSITIES.md). Thus a mixed sign model with the same lengths and mean-centered intercepts has strictly higher loss, and the comparison remains strict in a neighborhood of these parameters for each interior sparsity.

The row comparison holds for any number of partner inputs. Its use in a tied model requires the new Gram signs to be feasible. For the simplex sign orbits this feasibility follows by flipping column signs.

## A nonnegative offset for the profiled row

Reflect every positively signed partner and write the normalized score as $X-Y+B$, where $Y\ge0$ is independent of the own input. The gain after optimizing the nonnegative amplitude is $F=C^2/H$, with $H=\mathbb E[(X-Y+B)_+^2]$ and $C=\mathbb E[X(X-Y+B)_+]$. For every such $Y$, $F$ is nondecreasing for $B\le0$. Therefore a profiled comparison only needs nonnegative offsets, even for rows with more than two partners.

For $B\le0$ put $t=(1+B-Y)_+$ and $m_j=\mathbb E[t^j]$. Since $0\le t\le1$, integrating the uniform own input and its zero atom gives
$$
H=\frac{q}{3}m_3,\qquad
C=\frac{q}{6}(3m_2-m_3),\qquad
H_B=qm_2,\qquad
C_B=q(m_1-m_2/2).
$$
At points where $H>0$, the derivative of the gain has the sign of
$$
2C_BH-CH_B=\frac{q^2}{6}
\left(4m_1m_3-3m_2^2-m_2m_3\right).
$$
Cauchy–Schwarz for $t^{1/2}$ and $t^{3/2}$ gives $m_1m_3\ge m_2^2$, and $m_3\le m_2$. These inequalities make the displayed derivative nonnegative. The set on which $H>0$ is an interval above the zero-score region, where the gain is zero by definition. Moreover the derivative is strictly positive whenever $\Pr(0<t<1)>0$.
