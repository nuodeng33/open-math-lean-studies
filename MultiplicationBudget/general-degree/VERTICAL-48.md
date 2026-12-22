# Four distinct real passages of 48 through the same vertical flag

In the notation of [VERTICAL-57](VERTICAL-57.md), take any chart 8
space with
$$
 \begin{split}
    Q_0&=X^3,\quad L_0=X^5-rX^4,\quad H_0=X^8+A_7X^7+A_6X^6+A_4X^4,\\
    T&=X^{14}+\sum_{i\in\{4,6,7,9,10,11,12\}}T_i X^i .
 \end{split}
$$
Here the twelve controls of a finite prefix are replaced by
eleven free entries on the limiting space and one transverse
parameter. In this note $A_i$ are prefix entries, not output
coefficients.

**Theorem.** Each such space has at least four real analytic
continuations of the effective bases by history 48, for both
signs of $e=1/t$ near zero. They have $Q_e=X^3+eX^4$,
$T$ unchanged and
$$
             L_e=L_0+p_1 e X^6+O(e^2),\qquad
             H_e=H_0+p_2 e X^9+O(e^2).                             \tag{1}
$$
The four pairs $(p_1,p_2)$ are not contained in a union of
two parallel lines. Hence on the noncentral part of the strip
in [VERTICAL-FIRST](VERTICAL-FIRST.md) there are regular
programs in two different histories, with the quantified
slope separation there. This is a joint coverage statement
at each general real lift of chart 8. It requires no control
over the high blocks lacking such a lift.

## 1. The first four products

Work first at $e\ne0$ with normalized variable $y=X/t$.
Write
$$
 \begin{aligned}
  C&=X^8+2t X^7+\gamma t^2 X^6+\Delta t^3 X^5+re\Delta t^5 X^3,\\
  L_e&=C/(\Delta t^3)-rtQ_e,\qquad
  H_e=H_0+(X^{10}-tX^9)/(pt^2).
 \end{aligned}
$$
We solve for $\gamma,\Delta,p,z,m$ with $p\Delta\ne0$.
The first three products give $X^2,Q_e,C$ by
[JOINT-PLANE-56 §2](JOINT-PLANE-56.md). For the fourth
use the product
$$
       (C+mt^4(X^4+tX^3)+vX)(X^2-3tX)
$$
and add $zt^2 C$. For equality with $pt^2 H_e$ in degrees
five and up we need exactly
$$
  p=\gamma-6+z,\quad
  \Delta-3\gamma+2z=eA_7p,\quad
  m-3\Delta+z\gamma=e^2 A_6p,\quad
  re\Delta-2m+z\Delta=0.                                          \tag{2}
$$
All lower coefficients can be corrected by $v$ and the
readouts on $Q_e,\Pi_2$, since $X(X^2-3tX)$ supplies a
cubic modulo the quadratic. At zero the four linear
equations for given $z$ give
$$
   \gamma=\frac{2z(z-6)}{5z-18},\quad
   \Delta=\frac{-4z^2}{5z-18},\quad
   p=\frac{(z-6)(7z-18)}{5z-18},\quad m=3\Delta-z\gamma.             \tag{3}
$$
Thus any admissible $z$ below gives analytic elimination
in (2) near $e=0$. Equation (1) will use
$(p_1,p_2)=(\gamma/\Delta,-1/p)$ evaluated at (3).

## 2. The fifth product

Use
$$
 \begin{aligned}
  U&=y^4+y^3+ay^2+by+c,\quad \widehat C=e^8C(y/e),\\
  Z&=[(e^{14}T(y/e)-n\widehat C)/U]_{>0},\quad
  S=e^{14}T(y/e)-n\widehat C-ZU .
 \end{aligned}
$$
Brackets remove the constant as well as negative terms.
Write $Z_j=[y^j]Z$. The conditions are
$$
 \begin{aligned}
   Z_8-Z_5/\Delta&=p,\\
   Z_7-2 Z_5/\Delta&=e A_7 p,\\
   Z_6-\gamma Z_5/\Delta&=e^2 A_6 p,\\
   Z_4-Z_3+re Z_5&=e^4 A_4 p,\qquad S_4-S_3=0 .                    \tag{4}
 \end{aligned}
$$
In fact $Z_{10}=1,\ Z_9=-1$. The first four equations say
that $t^{10} Z(X/t)$ equals $pt^2 H_e$ modulo
$\langle L_e,Q_e,\Pi_2\rangle$, by reducing degree five with
$L_e$ and degree three with $Q_e$. The last equation says
that the remainder of degree at most four is in this same
space after restoring scale. The subtracted multiple of $C$
is available. Thus a single actual product by $t^4 U(X/t)$
and old readouts supply $T$. All terms are used.

## 3. A sextic independent of the eleven limiting coefficients

At $e=0$ call the left sides minus right sides of (4)
$F_1,\ldots,F_5$ in order. In $F_2-2F_1$ solve for $b$
and then in $F_3-\gamma F_1$ solve for $c$, both with
coefficient $-1$. Only $F_5$ now involves $n$, linearly.
After substituting (3) and the two solutions put
$$
       P=4z^2(5z-18) F_1,\qquad G=(5z-18)^3 F_4 .
$$
These are polynomials. In the variable $a$ the first is a
quadratic with leading coefficient $7(5z-18)^2$.
Division gives
$$
\begin{aligned}
 G\bmod P&=-2\rho(z),\\
 \rho(z)&=196z^6-4543z^5+41980z^4-198620z^3\\
        &\hspace{10mm} +511488z^2-684288z+373248 .
\end{aligned}
$$
No root of $\rho$ cancels the denominators or the required
$p,\Delta$. The numerator of $\partial_n F_5$ has
resultant against $P$ in $a$ coprime to $\rho$. Thus it is
nonzero at every candidate pair. The exact arithmetic in
[vertical_48.py](vertical_48.py) proves these identities
and counts four simple real roots of $\rho$. At each, the
discriminant of $P$ is strictly positive. The two values
of $a$ need not be counted separately as effective flags.

Here are the isolating intervals and direction bounds.
In the first column $10^7z$ lies strictly between the stated
integer and its successor. The other columns give $1000p_i$
with absolute error less than one.

| lower integer | $1000p_1$ | $1000p_2$ |
|---:|---:|---:|
|22088397|858|723|
|26466381|634|−2700|
|61743536|−14|−2927|
|67087333|−53|−757|

The tests count roots on rational intervals, including
exclusion of zeros of the discriminant and of the strict
direction bounds. Interval division gives six disjoint
ranges of slopes of the chords between these pairs. This
excludes both a collinear triple and any parallel pairing.

Every displayed solution is simple. After the regular
eliminations the two remaining equations can be taken
to be $\rho(z)=0$ and $P(a,z)=0$, with respective nonzero
pivots in $z,a$. The last equation has nonzero pivot in $n$.
The real analytic implicit function theorem applies for both
signs of $e$, with all limiting data allowed to vary. This
proves (1). In particular the argument constructs true
prelimit programs even when the raw inputs diverge. See
[the combined replay](vertical-passages-replay.txt).
