# Six signed counts for the positive-scale Z system

Use the notation and orientation of
[the G boundary calculation](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-g-boundary.md)
at commit ebd7f53001554bc0566b20fc881f3adabeaf2797, abbreviated GB.
The endpoints and their local orientations are those of GB §§4–6.
The sign convention is unchanged on passing from $\ell$ to $\lambda$
since $\ell=K\lambda$ and $K>0$.
The calculation below refines its two signed sums. It gives additional
open sets where the positive-scale system has real solutions even
though both previous sums vanish. It also gives an open set on which
all six refined sums vanish. This last statement concerns signed sums
and does not exclude real solutions.

## 1. Laurent form and the ordered signs

Take $S=X^{16}+\sum_{i=0}^{14}S_i X^i$ and
$R=\sum_{i=7}^{15}R_iX^i$. Lower coefficients of R are irrelevant
here. All expressions use the Laurent residue at infinity, with
$\operatorname{res}=[X^{-1}]$. Put
$$
 x=S_{14},\quad y=S_{13},\quad H=xy-4S_{11}/3,\quad\tau=R_{15},
 \qquad p=x-4a,\quad q=y-4b .
$$
Assume general real data, in particular $H\tau y\ne0$.
Let $e=X^4+aX^2+bX$, $f=e+\lambda$, $s=1/K>0$ and
$$
 B=\operatorname{res}(S/e^2),\quad
 T=\operatorname{res}(S/e^3)=3(pq-H)/4,\quad
 M=\operatorname{res}(S/e),\quad A=\operatorname{res}(eR/S).
$$
On the oriented curve use the first three functions
$$
 \begin{split}
 F&=T(\lambda^2-K/4)-M+sA,\qquad D_0=2T\lambda-B-\tau s,\\
 w_i&=\operatorname{res} X^i(sfR/S-S/f-KS/(4f^3)),\\
 C_*&=q w_1-pw_2,\qquad
 Y=s\operatorname{res}(f^2R/S)-\tau/4+2p w_2 .
 \end{split}                                                     \tag{1}
$$
Here $\Gamma=\{F=D_0=C_*=0,\ K>0\}$, and the Z system adds $Y=0$.
Write
$$
 \sigma_z=\operatorname{sgn}\det\partial_{K,\lambda,b,a}
                          (F,D_0,C_*,z),\qquad J=\sigma_Y .
$$
The first two equations are equivalent to $w_0=0$ and
$\tau+K\operatorname{res}(S/f^2)=0$. The latter expression equals
$-K D_0$ and $w_0=F-\lambda D_0$.
The last two equations together impose both choices of the last
term in $Y$, since $pw_2=qw_1$ along $\Gamma$.

For a direct check against GB, in
[the shifted seven equations](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-shift-high.md)
set $u=w=g=0$, $\ell=K\lambda$, $L=0$. Denote the positive shape
polynomial called F there by $F_{\rm old}$, its low correction by
$Q$, and its shift by $sh$. With $D'=S/f$, $P'=S/f^2$ put
$\mathcal A=KF_{\rm old}+Q-K^2D'$ and
$\mathcal B=sh-K^2P'/2$. Then $\deg\mathcal A\le4$, the cubic
coefficient is missing, and $\deg\mathcal B\le0$. These follow
by expanding $1/f$ at $e$ and using
$sh=[F_{\rm old}^2/S]_+/2-K^3/8$. The old remainder polynomial
$\mathfrak r$ satisfies
$$
 \frac{\mathfrak r}{K^3D'}
   =fR/S-\frac{K^2 S}{4f^3}+
     \frac{2(\mathcal A-f\mathcal B)}K+
      \frac{\mathcal A^2}{K^3D'}-\frac{\mathcal B}f
       -\frac{\mathcal B^2}{K^2D'} .
$$
The negative part of $\mathcal A-f\mathcal B$ is
$-K^2[D']_-/2$. In the last three terms the first negative
contribution above degree $-4$ is zero. At degree $-5$ they give
$-[X^{-1}]\mathcal B=-K\tau/2$ by the first equations.
Taking the rows at 10, 9 and 7 after subtracting the old 12
coefficient, and using $w_0=0$, yields
$$
 \frac{\pi_{10}}{K^3}=K w_1,\qquad
 \frac{\pi_9}{K^3}=K w_2,\qquad
 \frac{\pi_7-2b\pi_{10}-2a\pi_9}{K^3}
  =\operatorname{res}(f^2R/S)-\tau K/4+K(p w_2+q w_1).
$$
Indeed the slots $10,9,7$ of $D'$ are the same as those of
$[S/e]_+$, because $S/e^2$ misses slot 7.
Thus the last normalized GB row agrees with (1) modulo $C_*$.
The local orientations are unchanged.

## 2. The first refinement requires only the old univariate polynomials

Use $h=\operatorname{sgn}H$, $t=\operatorname{sgn}\tau$,
$y_0=\operatorname{sgn}y$. All vertex sums below run over regular
Z solutions at positive K. GB gives
$$
 G_1=\sum J=(n-2)h/2,\qquad
 G_0=\sum\operatorname{sgn}(T)J=2+J_*+J_{\rm cut},
$$
where $n$ is the real-root count of $p^3B(p,H/p)$.
On the hyperbola $T=0$ set
$$
    N=p^4(AB+\tau M),\quad D=p^4 B',\qquad
    W=\sum_{B'=0,\ B\tau>0}\operatorname{sgn}(pBB'').
$$
Primes in these expressions mean differentiation along $q=H/p$.
Define $J_*^p,J_{\rm cut}^p$ by multiplying **each summand**
of GB's $J_*,J_{\rm cut}$ by $\operatorname{sgn}p$, keeping the
original restrictions. For example
$$
 J_*^p=-h\sum_{B'=0,\ B\tau<0}\operatorname{sgn}(pB''N).
$$
For $J_{\rm cut}^p$ one may use the real roots of $N$ with
$B\tau<0$. Put $s=-B/\tau$, solve the quadratic $C_*(\lambda)=0$,
and add $-\operatorname{sgn}(N'C_*'(\lambda)Y)$ for each real
root. The prime on $C_*$ is in $\lambda$. Without the additional
weight the summand is $-\operatorname{sgn}(pN'C_*'(\lambda)Y)$.

On the side $\operatorname{sgn}T=h$, the ratio $pq/H$ is greater
than one. In particular this side has separate positive and
negative p domains with no axes. Their p-weighted difference is
$$
 \boxed{\displaystyle
 D_h=\sum_{\operatorname{sgn}T=h}\operatorname{sgn}(p)J
     =\tfrac12\{2t+y_0-hW+h(-1+J_*^p+J_{\rm cut}^p)\}.}           \tag{2}
$$
The two individual sums are $(G_1+hG_0\pm2D_h)/4$.
For a separate check put $n_+$ equal to the positive-root count
of $p^3B$, and $k_+=[-\tau y>0]+[\tau H>0]$. Then
$W=k_+-n_++(n-2)/2$. On either half-axis the signed count
of critical points with $B\tau>0$ is half the number of positive
ends of $\tau B$ minus half the zero count there. This follows
by following the sign of the derivative on the positive intervals,
using that $\tau B$ tends to infinity in absolute value at either
end of a half-axis. Subtraction gives the formula.

### Orientation check

For a piecewise constant weight $w$ on the oriented curve, a
simple transverse interior sign change of a local coordinate $z$
in a weight $\operatorname{sgn}(z)v$ contributes the correction
$-\sigma_z v\operatorname{sgn}Y$ to the endpoint sum.
This is the telescoping of right minus left signs of $Y$ divided
by two on oriented arcs. To get (2) use the weight
$\operatorname{sgn}(p)(1+h\operatorname{sgn}T)/2$. There is no
axis term because this weight vanishes near every axis. The
hyperbola contributes $hJ_{\rm cut}^p/2$.

For reference the endpoint contributions from GB with added
weights are as follows. A column denotes the signs of the indicated
factors times $\operatorname{sgn}Y$ in the endpoint calculation.

| End type | 1 | T | p | q | pq | pT |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Finite shape, GB §4 | $G_1$ | $J_*$ | $-hW$ | $-W$ | $hG_1$ | $J_*^p$ |
| Mixed small K, §6.1 | $t$ | 0 | $2t$ | $-1$ | 0 | $-1$ |
| Quadratic large K, §6.2 | 0 | 1 | $y_0$ | 0 | 1 | 0 |
| Quadratic small K, §6.2 | $-t$ | 1 | 0 | 0 | 1 | 0 |
| Linear dominant, §6.3 | 0 | 0 | 0 | 0 | 0 | 0 |

For the finite-shape ends $pq\to H$, giving their signs
directly from GB. For the mixed four roots the signs of p in
increasing root order are $+,-,+,+$ and those of q are
$t(-,+,-,+)$. The signs of Y are $t(+,-,+,+)$, each with
endpoint multiplier $1/2$. For the large-K quadratic ends with
$a_{\rm raw}$ of sign $e=\pm1$, the signs of $p,q,Y$ are
$-e,y_0,ey_0$, with multiplier $-1/2$. For small K these signs
are $-\mu y_0t,\mu y_0,t$ with the same multiplier for the two
choices $\mu=\pm1$. At each divergent shape the sign of T is
that of $pq$. The two sides of the last type have the same
signs of p and q and opposite orientations. These checks give
all entries from the unweighted local formulas.

## 3. The other four domains via two axis resultants

For the p cut take $(a,b)=(x/4,v)$, $i=1$, $u=q=y-4v$.
For the q cut take $(a,b)=(v,y/4)$, $i=2$, $u=p=x-4v$.
On either cut $T=-3H/4$ is constant, so eliminate $D_0$ by
$\lambda=(B+\tau s)/(2T)$. Introduce
$$
 \phi=\tau^2s^3+(2B\tau+4TA)s^2+(B^2-4TM)s-T^2 ,
$$
which is $4Ts F$ after substitution. Let
$Z=\operatorname{res}(e^2R/S)$ and $J_v=\operatorname{res}(X^i S/e)$.
Subscripts $v$ on $A,B,M,Z$ denote derivatives. A quadratic in s
representing $w_i$ modulo $\phi$ is
$$
 g=s(Z_v/2+\lambda A_v)-J_v-\lambda M_v+
                 B_v\left(\lambda^2+\frac{sA-M}{2T}\right).      \tag{3}
$$
Indeed expanding the reciprocal powers gives
$B_v(\lambda^2/2+1/(8s))$ for the last term before reduction.
Use $T(\lambda^2-1/(4s))=M-sA$.
On this cut the two equations are precisely $\phi=ug=0$,
with $s>0$. Here and below this notation means both $\phi=0$
and $ug=0$. The marked row becomes
$$
            Y_0=s(Z+2\lambda A+\tau\lambda^2)-\tau/4 .
$$
At either cut assign each real solution the sign
$$
       \epsilon=\operatorname{sgn}
       \left(Y_0\det\partial_{s,v}(\phi,ug)\right).             \tag{4}
$$
For the p cut the pivot of $D_0$ in $\lambda$ is $2T$, and
the last row p has pivot $-4$ in the last column a. Changing K
to s reverses orientation, and replacing the first row by
$\phi$ gives the factor $4Ts$. The signs cancel. For the q cut
the pivot $-4$ is in the preceding column b, and the third row
is now $-ug$, so the two additional reversals cancel. This proves
(4) directly in the original orientation.

For either axis first take the real positive roots of the cubic
$\phi$ at $u=0$. Then take
$$
                        P_i(v)=\operatorname{Res}_s(\phi,g).
$$
Writing $\phi=\sum f_j s^j$, $g=\sum g_j s^j$, put
$$
 \begin{split}
 L_0&=f_0g_2^2-f_2g_2g_0+f_3g_1g_0,\\
 L_1&=f_1g_2^2-f_2g_2g_1+f_3(g_1^2-g_2g_0).
 \end{split}
$$
These are the coefficients of $g_2^2\phi\bmod g$. At a root
of $P_i$ require $g_2L_1\ne0$, and substitute $s=-L_0/L_1$.
The checks below include the nonzero leading coefficients, simple
roots and separation from the common origin. The constant term
$-T^2$ of $\phi$ prevents an extraneous $s=0$.

The degrees of $P_1,P_2$ are at most 20 and 22 respectively.
For fixed axis let $|v|\to\infty$ over the complex numbers.
Here $B$ has degree three with nonzero leading coefficient,
$A$ is at most linear, $Z$ at most quadratic, and $M$ has degree
at most three for $i=1$, five for $i=2$. Also $J_v$ has degree
at most four or six, respectively. These follow directly by
expanding $S/e$. The cubic has one root $O(v^{-6})$ and two
of order $v^3$. Indeed under $s=v^3w$ its leading equation
is $w(\tau w+B_{\rm lead})^2=0$ and its root product is a
nonzero constant. For the small root $\lambda=O(v^3)$ and
$g=O(v^8)$. For the other two use
$\lambda^2=(M-sA)/T+1/(4s)$ to get
$\lambda=O(v^2)$ or $O(|v|^{5/2})$. Formula (3) gives
$g=O(v^6)$ or $O(v^7)$ respectively. Multiplication over the
three roots proves the bounds, as the cubic leading coefficient
is constant. The examples attain both bounds.

Let $A_p,A_q$ denote the sums of (4) on the respective cuts,
including the common points $p=q=0$. Let $B_p,B_q$ denote the
same sums with the extra weight $\operatorname{sgn}u$,
omitting those common points. The endpoint table gives
$$
 \begin{aligned}
    G_p&=\sum\operatorname{sgn}(p)J=2t+y_0-hW-A_p,\\
    G_q&=\sum\operatorname{sgn}(q)J=-1-W-A_q,\\
    G_{pq}&=\sum\operatorname{sgn}(pq)J=2+hG_1-B_p-B_q .
 \end{aligned}                                                     \tag{5}
$$
The shared points are simple in each single-axis test. The sign
of the product $pq$ does not change when both vanish simply.
This explains the omission in the last line.

For $i,j=\pm1$ the full quadrant sum on
$(\operatorname{sgn}p,\operatorname{sgn}q)=(i,j)$ is
$$
                 (G_1+iG_p+jG_q+ijG_{pq})/4 .
$$
When $ij=h$ remove the already computed region
$\operatorname{sgn}T=h$ of sign $i$ in p. This leaves all four
regions with $\operatorname{sgn}T=-h$. Adding their four counts
to the first two gives exactly $G_1$.

## 4. Reproduction and interpretation

Run `python -B z_six_regions.py` ([script](z_six_regions.py),
[exact and interval replay](z-six-regions-replay.txt)) with python-flint, keeping
assertions enabled. It uses the convention of GB's a_g_small.py,
starting a fresh Python Random(seed) and drawing the labels
$S_0,\ldots,S_{14},R_3,\ldots,R_{15}$ from the list
$(-3,-2,-1,1,2,3)$ in that order. Only $R_7,\ldots,R_{15}$
are used. The arithmetic uses rational polynomial operations
and 300-bit Arb enclosures. It checks the ten published $G_0$
values, compares the quadratic cut formula with separate signs
at the two roots, and verifies the original Laurent equations
at every relevant cut point with the constant in f included.
The interval substitution checks consistency. The exact existence
of the isolated cut points follows from the cubic and resultant
identities above. No solution of the full degree-244 equation
is claimed or required for these counts.

Use the region order
$$
 (h,+,h),\ (-h,+,+),\ (-h,+,-),\
 (h,-,-h),\ (-h,-,+),\ (-h,-,-)
$$
in signs of $(T,p,q)$. Each of the following rows has
$n=2,\ G_0=G_1=0$.

| Seed | $D_h$ | $G_p,G_q,G_{pq}$ | Six signed sums |
| --- | ---: | --- | --- |
| 3 | $-2$ | $-4,0,0$ | $-1,0,-1,1,1,0$ |
| 4 | $-2$ | $-2,2,0$ | $-1,1,-1,1,1,-1$ |
| 10 | $0$ | $0,-2,2$ | $0,0,0,0,-1,1$ |
| 70 | $0$ | $0,0,0$ | $0,0,0,0,0,0$ |

These are evaluations of the small formulas at the indicated data.
All strict tests persist under small real perturbations. Intersect
with the required generic locus from GB and its predecessor before
drawing conclusions about an actual fiber. This gives nonempty
Euclidean open sets. In particular this proves that the six
signed counts do not by themselves settle all of $n=2$.

For the seed-4 open set $h=+1$. Each of the six regions contains
at least one positive-scale solution. By
[the local lifting theorem for reciprocal g](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-reciprocal-g.md)
each such point supplies two real unordered A branches for
sufficiently large $|R_3|$ with $\operatorname{sgn}R_3=\operatorname{sgn}T$.
For the same general fixed upper labels, including the remaining
generic lower labels other than $R_3$, this accounts for at least
four distinct unordered branches at the positive end and eight at
the negative end. Distinct central points have disjoint small
neighborhoods in the recovered variables. Since fixing S makes
$Y_3$ an additive translate of $R_3$, the statement applies to
the corresponding two tails of the same target line.

This is an end count. It does not show that an arc with a positive
end also has a negative end, or that the two families between them
cover every finite $Y_3$. More generally the useful state of this
recurrence is a signed sum per open region, with the interior
crossings subtracted on each separating divisor. A nonzero entry
certifies a branch on that region. Cancellation of every entry
remains compatible with pairs of opposite orientations.
