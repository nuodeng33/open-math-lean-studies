# Uniform cubic readouts at the ordinary fifth coefficient

For $(m,n)=(6,32)$ and $(7,44)$ separately, work in the centered
monic real slice of degree $n$. Let $\mathcal R$ be the outputs
having a smooth local section by programs with at most $m$
nonscalar products. Set $E=\langle1,X,X^2,X^4\rangle$. Subscripts
on $Y$ and $P$ below denote ordinary coefficients.

## 1. A whole plane and its exterior estimate

For **every** $(a,b)\in\mathbb R^2\setminus\{(0,0)\}$ and $e\in E$,
$$
                     X^n+aX^3+bX^5+e\in\mathcal R .
$$
More generally there is a constant $C$ depending only on the
budget such that every $Y\notin\mathcal R$ satisfies
$$
 \boxed{
   \max\{|Y_3|^{1/(n-3)},|Y_5|^{1/(n-5)}\}\le
           C\max_{6\le i\le n-2}|Y_i|^{1/(n-i)} .}                \tag{1}
$$
This controls both low entries simultaneously.

For a bounded box of $P\in\Pi_{n-2}$, $r>0$ and any $\lambda\in
\mathbb R$, set $Y=X^n+rP+\lambda X^3+e$. Write $\omega=1/(n-6)$.
If regularity fails anywhere on this line, then
$$
       |P_5|\lesssim r^\omega,\qquad
       |\lambda+rP_3|\lesssim r^{1+3\omega}.                     \tag{2}
$$
Indeed the right side of (1) is $O(r^\omega)$, independently of
$\lambda$. Thus **every** $P$ with $P_5\ne0$ has an open neighborhood
of directions with a uniform punctured radial interval on which
all the cubic lines are regular. No sparsity restriction is needed.
The same conclusion holds for negative radii by using their magnitude.

The fraction of bases in a fixed full-dimensional bounded box
with even one failure on the line is $O(r^\omega)$. At $\lambda=0$
the fraction is $O(r^{4\omega})$ by the two independent widths.
In particular the missed fractions in ordinary balls at $X^n+E$
are $O(r^{2/13})$ and $O(r^{2/19})$ respectively, improving the
powers at these particular centers from
[the cubic remainder test](QUARTIC-POWERS-67.md). Leading
normalization and centering translation extend the ball bounds
to full coefficient space. These are smooth local coordinates
with bounded Jacobian and inverse near each center. The extra
two coordinates each cost a factor $O(r)$ in volume.

**Proof of (1).** The [closed cover](ordinary35.py) verifies regular
inverses on two edges
$$
       (a,b)=(1,v)\quad\text{or}\quad (v,1),\qquad -1\le v\le1 .
$$
Reflection $X\mapsto-X$ supplies the other two edges since both
entries are odd and $n$ is even. For a nonzero low pair write
$M=\max(|Y_3|^{1/(n-3)},|Y_5|^{1/(n-5)})$. In
$M^{-n}Y(MX)$ this pair is on the square boundary. Discard $E$
throughout. A neighborhood of that compact boundary is regular
by the local inverse theorem. If the right-hand maximum in (1)
is small compared to $M$, all the other active entries are
uniformly small, proving (1). Hold the dilation fixed at the
target when obtaining a smooth local inverse.

## 2. Exact verification of the two edges

Use [the physical equations](QUARTIC-POWERS-67.md) with
$U=X$, $Z=X^4$, $U^4=Z$ and $D_2=D_3=D_5=0$. Thus the equations
are in ordinary coefficients. The fourth product has pivot
$10hv$ at six or $77hv/9$ at seven, with both $h,v$ certified
nonzero. At seven the real splitting parameter is positive.
The rows are the 24 or 36 remaining active slots of that system.
For a square inverse of these slots, the three upper entries
may vary as external parameters, and the four free readouts
are restored at the end. The leading coefficient and translation
restore the full uncentered problem. Every product is taken on
the full polynomials.

The [driver](ordinary35.py) uses the arbitrary-precision arithmetic
of [QFACE-CERTIFICATE](QFACE-CERTIFICATE.md) with the ordinary
table throughout. It reads the files at [32](ordinary35-32.txt)
and [44](ordinary35-44.txt). Each line gives the fixed index 3 or 5
at value one, the left endpoint and length in units of $2^{-16}$
for the other coordinate, then $n-7$ proposed center entries in
units of $2^{-47}$. The unused sixth entry is zero. Both edges
are tiled from $-1$ to $1$ including all endpoints.

A Newton correction and degree-eight predictor only propose
integer data. The integer inequalities use the full residual,
derivative and bounds for terms at least quadratic in the errors
as in the cited proof. There is one varying parameter in the
two-variable arithmetic and the other has zero width. The
strict inclusion and guards hold on every closed interval.

| degree | fixed at one | intervals | maximum inclusion ratio | minimum guard magnitude |
|---|---:|---:|---:|---:|
| 32 | 3 | 8 | 0.972592636 | 0.128806822 |
| 32 | 5 | 8 | 0.926489540 | 0.427801759 |
| 44 | 3 | 13 | 0.984693597 | 0.038041722 |
| 44 | 5 | 8 | 0.977292509 | 0.595466320 |

The last column is a lower bound on the magnitudes of $h,v$
and, at 44, on the positive splitting parameter. The ratio column
is rounded upward. Run with Python 3.12, python-flint 0.9 and
[quartic_power_check.py](quartic_power_check.py) alongside.

~~~text
python -B ordinary35.py 32 --jobs 3
python -B ordinary35.py 44 --jobs 3
~~~

The [six-product transcript](ordinary35-32-replay.txt) and
[seven-product transcript](ordinary35-44-replay.txt) are separate.
