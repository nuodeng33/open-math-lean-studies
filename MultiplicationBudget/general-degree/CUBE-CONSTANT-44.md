# The constant-dominant octic on branch II

Use the conventions of [CUBE-ENDS-44](CUBE-ENDS-44.md), [CUBE-HEIGHT-44](CUBE-HEIGHT-44.md) and
[CUBE-MACRO-44](CUBE-MACRO-44.md). The last note leaves the shape with a dominant
constant term of $R$. We show here that also in this case the
signed quartic count $\mathcal A$ vanishes near the end.
Consequently the paired potential $\mathcal A^2/2$ has no
nonzero boundary terms on branch II. This is a cancellation
statement for the specified ends, not the vanishing of the
individual signed contributions, and not a proof that a
second mark exists.

## 1. Separating the constant exactly

Write $t=R(0)$, $R^\circ=R-t$ and put a superscript zero on
the Laurent cube root and polynomial parts computed at
$R^\circ$ instead. Thus
$$
     M^0=(Y/R^\circ)^{1/3},\quad P^0=[M^0]_+,\quad
     K^0=P^0-R^\circ W,\qquad Q^0=3R^\circ(M^0-P^0).
$$
The three logarithmic drops, hence the absence of slot seven
in $K^0$, are unchanged. Direct binomial expansion gives
$$
 \begin{split}
 P&=P^0-tW/3,\qquad K=K^0-4tW/3,\quad
 W=[P^0/R^\circ]_+,\\
             t(i,j)&=3(M^0_{-2},M^0_{-3}),\qquad
 \mathrm{res}(M^0)=\mathrm{res}(LM^0)=0 .                        \tag{1}
 \end{split}
$$
For the pair use $M=M^0-t M^0/(3 R^\circ)+O(X^{-4})$.
For the $L$ residue the linear term is $-t\chi/3=0$, and
the quadratic term after multiplication by $L$ has order
zero and misses the residue.

Modulo $O(X^{-2})$ there is an exact identity
$$
 Q=Q^0+t(2(M^0-P^0)-K^0)+t^2(W-M^0/(3R^\circ)).
$$
Indeed $Q=3R(M-P)+O(X^{-12})$ and this uses the first three
terms of the expansion of $M$. In particular
$$
 Q_{-1}=Q^0_{-1},\qquad Q_+=[Q^0]_+-tK^0+2t^2 W/3 .
$$
It is important here that $[Q^0]_+$ need not belong to $E$.
Its sixth and fifth entries are $ti,tj$, its seventh vanishes,
and its third entry is $tK_3$, by (1) and $\chi=0$.
Write $B_K=LA+rhX^3$, $A=iX^2+jX$, and
$K^0=B_K+e_K$ with $e_K\in E$. Thus
$$
       [Q^0]_+=t B_K+e_Q,\qquad e_Q\in E .
$$
As the denominator change on products of order at most 12
does not affect the residue, $J=\mathrm{res}((K^0)^2/R^\circ)$.
Furthermore, by $\chi=0$ the branch equation gives
$$
 \frac zt=\frac12-\frac{
     t\,\mathrm{res}(B_K K^0/R^\circ)
       +\mathrm{res}(e_Q K^0/R^\circ)-r Q^0_{-1}}
                       {2t J}.                                     \tag{2}
$$
For this calculation the $W$ term has zero pairing with $K^0$
and $Q^\sharp$ has zero pairing with $W$.
The scalar $D$ below denotes $v_5-2e$, with $U=u-2d$ as
in CUBE-ENDS-44. We continue to use $k=(U,D)$ and
$d_* = Uj-Di$ from CUBE-HEIGHT-44.

## 2. Re-centering and a lower normalization

Put $Z=(Y/L^3)^{1/4}$, $Z_+^*=[Z]_{>0}$,
$E_\ell=\mathrm{res}(Z L^\ell)$ and
$p=R_4-Z_4$ (so here $p$ differs from the fourth slot used
in CUBE-MACRO-44). Define $\beta=Di+Uj$.
The identities from CUBE-HEIGHT-44 §9 are equivalently
$$
 \begin{split}
 R^\circ&=Z_+^*+p\psi-\tfrac34 A,\\
 E_0+ph&=\tfrac34\beta,\qquad
 p^2h=\tfrac32 p\beta-6E_1-\tfrac98 ij.                           \tag{3}
 \end{split}
$$
They are free of pole denominators and so hold on passage to
a bounded limit including $h=0$. The constant term of $R^\circ$
is zero by definition.

For later estimates use the further exact equality
$$
 \begin{split}
 0={}&\tfrac43 E_2+\tfrac29(-2pE_1+\mathcal Q)
       +\tfrac4{81}(p^3 h-\tfrac94p^2\beta+\tfrac{27}8pij),\\
 T_*={}&Z-R+pR/L,\qquad
 \mathcal Q=\mathrm{res}(L^2 T_*^2/R).                             \tag{4}
 \end{split}
$$
Indeed $T_*$ has order at most two with polynomial part
$3A/4+\mathrm{const}$, and residue $3\beta/4$ by (3).
Expand $L M=L^2R(1-p/L+T_*/R)^{4/3}$ through the cubic.
The pure quartic term has order zero with no residue, all
other omitted terms have smaller order than $-1$. Use
$\mathrm{res}(LT_*^2/R)=9ij/8$. Replacing $R$ by
$R^\circ$ in the expression for $T_*$ preserves (4) with
$R^\circ$ in $\mathcal Q$, by (1). In fact if
$B_i=[X^{-i}]L^2/R^\circ$, the constant of $T_*$ drops out
of this residue because $B_2=-U,B_3=-D$ and
$(T_*)_{-1}=3\beta/4$. Thus with $T_*^0=Z-R^\circ+pR^\circ/L$,
$$
 \mathcal Q=\tfrac9{16}(2ij B_4+i^2 B_5-Dj^2)+
  \tfrac32\{i(T_*^0)_{-3}+j(T_*^0)_{-2}-\tfrac34 U i\beta\}.         \tag{5}
$$

Assume now that the absolute constant dominates in the original
weighted normalization. If the remaining entries are unbounded,
rescale using the largest weighted root among
$d,e,R_4,R_2,R_1$, **without** $t$. Use $\rho$ for the reciprocal
scale, and still write $t$ for the scaled constant.
Then $|t|\to\infty$, and the other five scaled parameters
have a finite nonzero limiting tuple on a subsequence.
By (1), $i,j\to0$.

A limit with $h\ne0$ would have $r=0$ and therefore
$R^\circ=H^\circ$ in LOG notation. By (3),(4) it would satisfy
$$
             E_1=-h\eta^2/6,\quad E_2=5h\eta^3/54,
                         \qquad \eta=E_0/h=-p .
$$
These are the LOG cusp equations. They have no monomial
solution with $de\ne0$. Indeed, with $m=e^2/d^3$, put
$$
 A_0=(15-4m)/32,\quad A_1=3(40m-19)/2048,\quad
 A_2=5(672m^2-2660m+437)/458752 .
$$
The expressions $A_1+A_0^2/6,A_2-5A_0^3/54$ are coprime by
polynomial division. They are the normalized equations above
as in [LOG-CONE-44](LOG-CONE-44.md) §2.

At $h=0$ in the limit one has $de=0$ and $E_0=0$.
At $d=0,e\ne0$ the latter is impossible since
$E_0=\binom{-3/4}{3}e^3$ in the monomial limit.
If $d\ne0,e\to0$, put $b=\max(|e|,\rho^3)$.
The odd entry $R_1$ of the octic is $O(b+|j|)$ by (3), and
all odd coefficients of the scaled target are $O(b)$.
Thus the odd slot $M^0_{-3}=O(b+|j|)$ gives
$j=O(b/|t|)$. Hence $\beta=o(b)$.
Use a uniform argument even if $p$ is small. Divide the
relations (3),(4) by $b$ and pass to a subsequence. In (5)
the odd entries are $O(b)$, so $\mathcal Q=o(b)$.
The first two ratios satisfy
$$
      E_0/b=-p h/b+o(1),\qquad E_1/b=-p^2 h/(6b)+o(1).
$$
If $h/b$ tends to zero, $E_0/b$ also does. But
$h=7d(11e-\rho^3Y_{41})/16+o(b)$ and
$E_0=\binom{-3/4}{3}d^3(\rho^3Y_{41}-15e)/4+o(b)$,
which cannot both vanish at this scale. Otherwise the
ratios imply $\xi\to0$, impossible by
LOG-CONE-44 §2, where $\xi/d^4$ tends to
$(8r'^2+24r'+27)/768$ with the finite limiting ratio
$r'=\lim\rho^3 Y_{41}/(11e-\rho^3Y_{41})$.
Thus $d,e\to0$. Now $p$ has nonzero limit by the first
line of (3) and the choice of normalization.

## 3. The quartic must stay finite before scaling

We are now in the lower normalization just described, with
$p$ bounded away from zero, $d,e\to0$, and $|t|\to\infty$.
Put
$$
      l=\max(\rho,\sqrt{|d|},|e|^{1/3}),\qquad
      b=\max(\rho^3,|e|),\qquad \lambda=1/|t|.
$$
A target entry of even drop $m$ is $O(l^m)$ and one of odd
drop $m$ is $O(l^{m-3}b)$. The same rules hold for
polynomial expressions of these weights in the target,
$d,e$, using $b\le l^3$. In particular
$E_i=O(l^{6+4i} b)$ and $U=O(l^2),D=O(b)$.

The pair from (1) has the uniform estimates
$$
 i=c_t U+O(\lambda l^6),\qquad
 j=c_t D+O(\lambda l^4 b),\qquad
 c_t=-14p^3/(27t)+O(\lambda^2).                                   \tag{6}
$$
To see this, the equations $i=3M^0_{-2}/t,j=3M^0_{-3}/t$
in (3) have identity derivative in $i,j$ at $1/t=0$.
Solve near zero and expand in weights, assigning $p$ and $1/t$
weight zero modulo four. By equivariance under fourth roots
of unity the next weights after $2,3$ are $6,7$ respectively.
All terms have a factor $1/t$; all odd terms have the additional
odd size bound. For the first coefficients use the linear
rows of CUBE-MACRO-44 §4 with its constant set to zero:
here $R_2=p(u-d)-3i/4$ through weight two and
$R_1=p(v_5-e)-3j/4$ through weight three. The two rows give
$$
 M^0_{-2}=(-14p^3 U+63p^2 i/2)/81,\qquad
 M^0_{-3}=(-14p^3 D+63p^2 j/2)/81
$$
at these weights. This proves the common coefficient in (6).

Write $L_0=l^6 b$. It follows that
$$
 \beta=2c_t UD+O(\lambda L_0),\quad
 ij=O(\lambda|\beta|+\lambda^2L_0),\quad
 h=O(|\beta|+L_0)
$$
by (3). In (5), $B_4=O(1), B_5=O(l^2 b)$, and
$$
 (T_*^0)_{-2}=p^2 U+O(l^6+|i|),\quad
 (T_*^0)_{-3}=p^2 D+O(l^4 b+|j|).
$$
These last bounds follow at once from (3) after division by $L$.
Thus
$\mathcal Q=(3/2)p^2\beta+O(\lambda L_0+\lambda|\beta|)$.
Substitute the last equation of (3) into (4) to get
$$
 0=\tfrac8{27}p^2\beta-\tfrac{20}{27}pE_1+
                        O(l^8L_0+\lambda L_0+\lambda|\beta|).
$$
Consequently
$$
      \beta=O((l^4+\lambda)L_0),\qquad
                   E_0,h=O((l^4+\lambda)L_0) .                      \tag{7}
$$

If $l/\rho$ were unbounded, divide the two latter expressions
by $l^9,l^5$ respectively. The normalized monomial limits force
$d/l^2$ nonzero and $e/l^3\to0$ by the same argument excluding
$d=0,e\ne0$ in §2. But now dividing $E_0,h$ by $l^6 b,l^2 b$
again gives two zero limits. The same two independent leading
linear forms in $e,\rho^3Y_{41}$ as in §2, with $d$ replaced by
$d/l^2$, make this impossible. Hence $l=O(\rho)$, which says
the original $d,e$ are bounded.

## 4. An intersection with $h=E_0=0$

Return to unscaled variables. Here $|p|\to\infty$ and
$|t|/p^2\to\infty$. By (7) the limiting quartic has
$h=E_0=0$. At such a point $UD,E_1$ and the Jacobian of
$(h,E_0)$ are all nonzero by LOG-CONE-44 §§1,3.
In scaled variables $|UD|$ is now comparable to $\rho^5$.
By (6),(7), $\lambda=O(\rho^8)$, and equation (4) as reduced
above gives $\beta\sim5 E_1/(2p)$. Equivalently in unscaled
variables,
$$
 \beta\sim -28 p^3 UD/(27t)\sim5E_1/(2p),\quad
 h\sim-9E_1/(4p^2),\quad r/p\to-10/9,\quad
 |t|\asymp |p|^4 .                                                 \tag{8}
$$
The same letters denote current, not frozen, values.

We need the first transverse term of $(i,j)$ because
its leading term in (6) is parallel to $k$. Write
$$
 Z_+^*-L\psi=hX^3+a_4\psi+b_2 X^2+b_1 X,\qquad B=(b_2,b_1).
$$
The determinant $\det(k,B)$ has nonzero limit by
LOG-CONE-44 §3 and [LOG-MARK-44](LOG-MARK-44.md) §4:
at the intersection it equals
$U[Z/L]_{-3}-D[Z/L]_{-2}$.
Direct expansion gives
$$
 \begin{split}
 (M^0_{-2},M^0_{-3})
      &=-14p^3 k/81-2p^2(B+a_4 k)/9+O(|p|),\\
  K^0&=(14p^2/9+4p a_4/3)\psi
                  +(4p/3)(b_2 X^2+b_1 X)+O(1)
                                      \pmod{\mathbb R}.            \tag{9}
 \end{split}
$$
The last $O(1)$ concerns the coefficient norm, and the entries
at $6,5,3$ are actually $O(1/|p|)$ by (1),(3).
To check (9), put $N=Z-R^\circ=-p\psi+3A/4+O(X^0)$ and use
$$
      M^0=L R^\circ+\tfrac43 LN+
           \tfrac29 LN^2/R^\circ-\tfrac4{81}LN^3/(R^\circ)^2
                                      +O(X^{-4})
$$
for the relevant slots through $-3$.
In the quadratic term the required coefficients of
$L\psi^2/R^\circ$ are $-p k-B-a_4k+O(1/|p|)$:
write $L\psi^2/R^\circ=\psi-\psi(R^\circ-L\psi)/R^\circ$.
In the cubic term those of $L\psi^3/(R^\circ)^2$ are $k$.
The terms involving $A$ contribute at most $O(|p|)$ in these
slots since $(i,j)=O(1/|p|)$. The nonnegative slots follow by
the same expansion and $[L\psi^2/R^\circ]_{>0}=\psi$.
In particular $|d_*|\asymp |p|^{-2}$ and
$$
   J\sim (28/9)p^2\beta,\qquad
   \mathrm{res}(B_K K^0/R^\circ)\sim J/2.                          \tag{10}
$$
Indeed $B_K$ has size $O(1/|p|)$ and
$\mathrm{res}(\psi B_K/R^\circ)=rh=\beta$.
The square of $B_K$ contributes $O(1/|p|)$ by the series
coefficients through drop five, which grow at most linearly
in $p$. Squares or products of entries in $E$ have zero
residue on division by $R^\circ$.

Here the nonconstant part of $e_Q$ is $O(p^4)$ and
$$
                       Q^0_{-1}\sim-14 p^4 UD/81 .                 \tag{11}
$$
For the bound on $e_Q$ work with $3R^\circ M^0$ in the
nonpolynomial part, or use $3R^\circ(M^0-P^0)$ and the series
in (9) through slot $-8$. In the latter expansion the negative
entries through $-7$ are $O(p^4)$ by the weights, since the growing entries have weight at least four
and grow at most linearly in $p$. More explicitly in
$Q^0=3 R^\circ(M^0-P^0)$ the entries of $e_Q$ at $4,2,1$
can use at most the $-7$ slot of $M^0$ and the $-1,-2,-3$
slots multiplied by $p$. The constant of $e_Q$ is immaterial
in every residue and may be discarded.

For (11) use a binomial coefficient directly. The residue
$3\mathrm{res}(Y^{1/3}(R^\circ)^{2/3})$ has weight 21,
so its degree in $p$ is at most five with $R^\circ$
as in (3) at fixed $i,j$. The fifth power misses the
residue by centering. For the fourth power only the first
five relative drops of $R^\circ-p\psi$ and of $Z$ are needed,
and they agree. Thus
$$
 [p^4]Q^0_{-1}
       =3\binom{2/3}4\mathrm{res}(L\psi^4/(Z_+^*)^2)
                  \longrightarrow -14UD/81
$$
in the sense of evaluating this leading coefficient on the
approaching flags, since $h\to0$ and then the residue in this
display is $2UD$. The other polynomial coefficients stay bounded.
This also gives an independent check on (9): its cubic and
quadratic contributions in the two negative slots use
$\binom{-1/3}3L\psi^3/(Z_+^*)^2$ and
$\binom{-1/3}2L\psi^2/Z_+^*$ up to the already estimated
terms involving $A$. In the latter the exact coefficient at
$-3$ before the binomial factor is $-a_4D-b_1+hd$; the $hd$
term tends to zero at order $1/p^2$.

It follows from (2),(8)–(11) that
$$
             \frac zt\longrightarrow
              \theta=\frac14-\frac5{168}=\frac{37}{168}.
$$
In particular the $t B_K$ part of $[Q^0]_+$ in (2) is
essential. Its contribution to the ratio is $-1/4$.
Finally the first low coordinate of CUBE-HEIGHT-44 (1) satisfies
$$
           b_1^{\rm mark}/t^2\longrightarrow
                   1/3-4\theta/3+3\theta^2/2 .                    \tag{12}
$$
To see this, the coefficient of $L^2$ from the explicit large
terms in $vL+z(WK'-HA)$ is $t^2/3-4tz/3+3z^2/2$.
The correction in $Q^\sharp$ times $L$ is purely cubic modulo
$V$. In the other terms the entries of $e_Q$ cost $O(p^4)$,
those of $t e_K$ and $z K^0$ cost $O(|p|^6)$, ignoring
constants, and $zHA$ has no larger cost in rows $8,6,5$
because $H_4,H_2,H_1=O(|p|)$. Reduction by the octic on
these three entries has bounded coefficients. The $L^2$ entry
after changing low basis costs at most another $O(|p|)$
by (9) and $|d_*|\asymp |p|^{-2}$. The omitted quotient
$[(K')^2/S]_+$ has only a cubic non-old term. Hence all errors
are $o(t^2)$. The discriminant divided by $t^2$ tends to
$\theta^2-4(1/3-4\theta/3+3\theta^2/2)<0$.
This proves zero paired potential in the remaining unbounded
lower normalization.

## 5. Bounded lower entries and the cusp

It remains that $|t|\to\infty$ but the other five unscaled flag
entries stay bounded. Then $i,j=O(1/|t|)$ by (1).
A limit with $h=0$ would have $E_0=E_1=0$ by (3),
excluded over general target data. Otherwise (3) gives $r\to0$
and at the limit $R^\circ=H^\circ$ of LOG-CONE-44.
By (4) and the same calculation as in §2, the limiting foot
satisfies the two LOG cusp equations. These points are finite
for general targets.

At one such point denote by $I,J'$ the limits of $ti,tj$
from (1). The pair $I,J'$ can be prescribed freely by $Y_{30},Y_{29}$,
and the slots $2,1$ of the limiting $e_K$ are free by
$Y_{34},Y_{33}$, recalculating the two LOG cusp pivots at
$31,27$ if needed. Thus $t d_*$ has nonzero limit and the
limit of $t\,\mathrm{res}(e_K B_K/R^\circ)$ is nonzero,
since the latter has slopes $J',I$ in these two slots.
Genericity applies at every such point by the same independent
pivots and dimension count. Hence $tJ$ has nonzero limit,
$\mathrm{res}(B_K K^0/R^\circ)\sim J/2$, and the other two
terms of the numerator in (2) tend to zero.
It follows that $z/t\to1/4$. Formula (12) again applies,
now with error $O(|t|)$ before division by $t^2$ because
the low basis conversion to the first coordinate costs only
$O((|i|+|j|)/|d_*|)=O(1)$. Thus $b_1^{\rm mark}/t^2\to3/32$
and again the limiting discriminant is strictly negative.

Combining §§1–5 with CUBE-MACRO-44 and CUBE-HEIGHT-44 gives
zero for the sum of the two signed contributions over all
regular branch II intervals on the limiting real curve.
More precisely, cut the smooth portions at the nodes and
at the points where the boundary charts end, and apply (8)
of CUBE-HEIGHT-44 on ordinary compact subarcs. The semialgebraic
curves have finitely many such pieces. At each omitted end
the paired potential is zero on a sufficiently small one-sided
subarc by the estimates. Closed components have zero net
paired contribution directly. The analogous single-$\delta$
formula must retain the row-19 cuts from (9) of that note.
There is no assumption here about additional marking families
that leave the ordinary chart simultaneously with a degeneration
of the limiting flags themselves.


Run [cube_constant.py](cube_constant.py) with assertions enabled to check the
coefficient extractions for (9),(11), the leading reduction
of (4), and the two strict signs in (12). The resulting
normalized discriminants are $-3775/9408$ and $-5/16$.
See [cube-constant-replay.txt](cube-constant-replay.txt). The sequence estimates are proved
in the text.
