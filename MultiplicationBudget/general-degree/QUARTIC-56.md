# Two opposite quartics at degree 56

Fix a centered monic real target
$$
 Y=X^{56}+\sum_{i=5}^{54} u_i X^i + A X^4+B X^3+v,\qquad \deg v\le 2.
$$
Define the scale from the **higher coefficients only** by
$$
              S=\max_{5\le i\le54}(2^{58}|u_i|)^{1/(56-i)} .
$$

**Theorem.** If
$$
                \max(|A|^{1/52},|B|^{1/53})>64 S,                 \tag{1}
$$
there are two regular eight-product evaluations of this exact
polynomial, both of history 55 in [the full list](eight-flags-replay.txt).
In one, the second product space contains $X^4+tX^3$ with $t>0$.
In the other it does so with $t<0$. The two spaces are different.
Each solution admits a real analytic choice on a neighborhood in
the full coefficient space. There is no size bound on the allowed
programs in the problem.

In particular every $X^{56}+A X^4+B X^3+v$ is exactly evaluable,
including $A=B=0$ by the chain $2,4,6,7,14,28,56$. For arbitrary
fixed high coefficients, (1) covers the **whole exterior** in the
two remaining coordinates. The result for the quartic is important
here. In the [earlier cubic construction](CUBIC-LINE.md) the
centered quartic was a free readout of slope zero. Varying that
readout alone has no effect on the cubic.

An additional conclusion concerns the **same** fixed high coefficients.
For every sufficiently large prescribed positive or negative slope
$t$, there are two whole attainable lines $B=tA+b$ with opposite
intercepts. Each is obtained with one choice of all the products
before changing the readout. The limiting arcs and slopes are in §3.
See [the full gap geometry](PLANE-GAPS.md) for the consequence
for actual typical costs.

## 1. A real chart with movable quartic

The pivot list is $2,4,6,7,14,28,21,56$. Use $S_2=X^2$ and
$$
 Q=X^4+tX^3,\qquad C=X^6+aX^5+bX^3,\qquad T=X^7+cX^5+dX^3 .
$$
All five parameters are unrestricted. Indeed form $Q=S_2(S_2+tX)$,
then use
$$
\begin{aligned}
 \mu&=a-t,\quad p=b+\mu t^2,\\
 C&=(Q+pX)(S_2+\mu X)-\mu t Q-p\mu S_2,\\
 f&=c+a^2,\quad g=b+ft,\quad j=d+ab+gt,\\
 T&=(C+fQ+jS_2)X-aC-gQ .
\end{aligned}
$$
The four products give $V=(T,C,Q,S_2,X)$ and the constant.
Use $[z_{i:j}]_V$ for the linear combination on the indicated
list, with zero-based, half-open indices. The 55 real parameters
start with
$$
 z_{0:12}=(t,a,b,c,d,w,l,n_2,n_1,r,h_2,h_1).
$$
The fifth product gives the monic centered fourteen
$$
 U=T+rQ+h_2S_2+h_1X,\qquad Z=wC+lQ+n_2S_2+n_1X,\qquad
 H=(U+Z)(U-Z)+[z_{12:17}]_V .
$$
Put
$$
\begin{aligned}
 N&=[z_{17:22}]_V,\quad R=T+[z_{22:26}]_{(C,Q,S_2,X)},\quad
 L=[z_{26:31}]_V,\\
 (s,e,q)&=z_{31:34},\qquad s>0,\qquad D=H-eR/2 .
\end{aligned}
$$
Use products six and seven for the two real differences of squares
$$
 P_\pm=(D\pm sR)^2-(N\pm sL)^2,\quad
 P=(P_++P_-)/2,\quad J_0=(P_+-P_-)/(4s)=DR-NL .
$$
The last two elements are monic of degrees 28 and 21. Finally with
$W=(H,T,C,Q,S_2,X,1)$ take
$$
 J=qJ_0+[z_{34:41}]_W,\qquad M=P+eJ_0+[z_{41:48}]_W,\qquad
             \Phi=(M+J)(M-J)+[z_{48:55}]_W .                       \tag{2}
$$
No intermediate power is truncated. The $X^{55}$ coefficient of
$\Phi$ vanishes identically because $H_{13}=0$. The remaining
55 rows are the centered coefficient map. The expression through
$J_0=DR-NL$ is an identity for evaluating that map and its
derivatives. The two real products $P_\pm$ suffice in a program.

## 2. The two centers

Use [integer data](quartic55.json) at the targets
$X^{56}+\sigma X^4$, $\sigma=\pm1$. The stored entry at index
31 is a proposal for $s^2$, with all entries in units of $2^{-46}$.
[Forward verification](quartic_forward.py) uses interval arithmetic
with integer endpoints via [the dyadic module](dyadic_chart.py).
Take the positive square root on the dyadic grid, then four
point Newton proposals. With the resulting center $z_*$,
the script checks, on the entire maximum-norm box of radius $2^{-40}$,
$$
 s>1/4,\quad 1/5<\sigma t<1,\quad
 \|L_*\|_\infty<2^{16},\qquad
 \|I-L_*D\Phi\|_\infty<1/4,\qquad
 \|L_* (\Phi(z_*)-\text{target})\|_\infty<2^{-145}.
$$
Here $L_*$ is a fixed real matrix and the norms on matrices are
maximum absolute row sums. Since
$2^{-145}+2^{16-58}+2^{-40}/4<2^{-40}$, the preconditioned fixed
point map is a contraction into the box for every target within
$2^{-58}$ of the center target. This proves existence, uniqueness
in the box, regularity, and an inverse derivative bound $2^{17}$.
It gives a single real analytic branch there by local uniqueness.

[Independent reverse verification](quartic_arb.py) uses python-flint,
$s^2$ as variable, the expanded polar mean and a polynomial reverse
derivative. It proves a contraction on a smaller box at each target.
[Both replays](quartic-replay.txt) use assertions enabled. The broader
perturbation bound above uses the forward check.

## 3. Whole lines for fixed high coefficients

Choose $\lambda$ real with $|\lambda|\ge S$, $\lambda\ne0$. In the
$\sigma$ box solve for
$$
          X^{56}+\sigma X^4+\sum_{i=5}^{54}u_i\lambda^{i-56}X^i .
$$
Write $\tau_\sigma(\lambda)$ for its quartic coefficient $t$ in
the **second product**. The inverse estimate gives
$$
 1/5<\sigma\tau_\sigma<1,\qquad
 |\lambda\,\tau_\sigma'|\le 51\cdot 2^{17-58}<1/100 .
$$
Undo the scaling by $P(X)\mapsto\lambda^{56}P(X/\lambda)$
on the output. Each degree-$j$ intermediate is transformed by
$P(X)\mapsto\lambda^jP(X/\lambda)$. For negative $\lambda$ take
$s_{\rm new}=|\lambda|^7 s$ and exchange the two labels on
$P_\pm$. Both $e$ and $q$ are multiplied by $\lambda^7$, and
$J_0$ transforms with degree 21, preserving (2).
The available monic quartic has slope
$t=\lambda\tau_\sigma(\lambda)$. Vary its final readout to get
the entire line
$$
                  B=t(A-\sigma\lambda^{52}).                      \tag{3}
$$
All terms of degree at most two can be assigned freely. Keeping
$\sigma$ and the sign $\delta$ of $t$ fixed determines
$\lambda=\delta\sigma r_0$ with $r_0>0$. Then
$$
           t=\delta p(r_0),\qquad
           r_0/5<p(r_0)<r_0,\qquad 0<p'(r_0)<2 .                   \tag{4}
$$
The function $p$ may depend on both signs and all the high data.
It covers a positive tail. For each sufficiently large $|t|$
we can therefore use both values of $\sigma$ in (3), giving
opposite nonzero intercepts of magnitude $|t|r_0^{52}$.
In particular the intercept divided by $|t|$ tends to infinity
in magnitude. The first correction in $\tau_\sigma$ from its
center value is $O_u(r_0^{-2})$ by centering.

## 4. Real coverage with both signs of slope

Prescribe $\delta$ arbitrarily. It remains to solve
$$
                    \delta B=p(r_0)(A-\sigma r_0^{52})             \tag{5}
$$
with nonzero derivative on the right. For a sufficiently large
$r_0$ the right hand side has sign $-\sigma$ and unbounded
magnitude. Whenever $r_0^{52}\ge |A|/2$ the derivative has
strict sign $-\sigma$. To see this, multiply it by $-\sigma$ and use
$52p(r_0)r_0^{51}-p'(r_0)r_0^{52}>0$ if $\sigma A>r_0^{52}$,
and otherwise both terms have the required weak sign with
the first strict.

If $|A|^{1/52}\le64 S$ and $S>0$, then (1) gives
$|B|>(64S)^{53}$. Take $\sigma=-\operatorname{sgn}(\delta B)$
and start at $r_0=2S$ where the magnitude is bounded by
$2S((64S)^{52}+(2S)^{52})<|B|$.
At a crossing it has sign $-\sigma$, whence
$r_0^{52}>\sigma A$ and the derivative is nonzero. If $S=A=0$,
start sufficiently close to zero with the same sign choice.

Now suppose $R=|A|^{1/52}>64S$. For $|B|\le R^{53}/16$
use $\sigma=\operatorname{sgn} A$ and start at
$r_0=R/2^{1/52}$. The right hand side has sign $\sigma$
and magnitude greater than $R^{53}/16$, by (4) and
$10\cdot 2^{1/52}<16$. The whole succeeding interval has
strict derivative as above. For $|B|>R^{53}/16$ start at
$r_0=2S$ or sufficiently close to zero if $S=0$.
Its initial magnitude is below $|B|$ since
$2S(R^{52}+(2S)^{52})<R^{53}/16$.
Again take $\sigma=-\operatorname{sgn}(\delta B)$ and the crossing
has nonzero derivative.

At any such crossing the implicit function theorem in (5) gives
a local analytic solution in $A,B,u$. Returning through (2)–(3)
gives a real analytic section by actual products. Centering the
input by translation and normalizing the leading coefficient are
also analytic locally and reversible. This proves (1). The proof
allows separate branches for the two signs. It does not construct
one continuous inverse around a whole circle or across the
remaining bounded region.
