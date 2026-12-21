# Exhaustion when the constant dominates the octic at 44

Use the same actual weak factors and real marking curve as in
[CUBE-ENDS-44](CUBE-ENDS-44.md) and
[MARK-CUTS-44](MARK-CUTS-44.md). The prefix and $F,G$
modulo $V$ stay bounded, $h$ stays away from zero,
and $Y$ is fixed and general. This note takes the other range
of the old coefficients:
$$
                         |G_0|/(1+|G_8|)\longrightarrow\infty .
$$
These two subscripts denote ordinary coefficients before subtracting
any old readout. As usual, take subsequences to discuss limits.

**Theorem.** Every actual single-mark end in this range is one
of the following, using the shifts $s=G_8-S_8,\ b=G_0-S_0$,
$S=\sqrt{Y/W}$ and $W=[Y/G^2]_+=L+c$.

* $|s|\to\infty$ and $s^3/b$ has a nonzero finite limit.
  These are exactly the ordinary ends of
  [LOG-END-FLUX](LOG-END-FLUX.md), including marks going to infinity.
* $|s|\to\infty$ and $s^2/(2b)$ has a nonzero finite limit.
  These occur over feet $f_1=f_2=a_0=0$ of
  [LOG-CONE-44](LOG-CONE-44.md). For each such foot, at each
  sign of the first-square minimum $\delta$ and each integer
  level of the real cut test, the net end weight is **zero**.

In particular these rates together retain the full nonzero-level
imbalance of LOG-END-FLUX. An alternative end cannot be obtained
by choosing an intermediate power, a logarithmic correction to a
power, or sending only $b$ to infinity with bounded $s$.
The result is conditional on the boundedness and prefix guards
above. It is not a determination of global real density.

## 1. Two bounded shifts and a necessary rate bound

Write $R$ for the **constant-free** octic cross coefficient of $G$,
so $R\in H+E_+$ and $G-TR\in\mathcal U=(E+\langle H\rangle)^2$.
Set
$$
 \begin{gathered}
   G=\bar G+sR+b,\quad J=Y/\bar G^2,\quad P=[JR]_+,\quad
   \bar F=[Y/\bar G]_+,\qquad F=\bar F-sP-bW+s^2,\\
   N=\bar F-W\bar G,\quad B=\bar G-RP,\quad
   C=\bar F R-\bar G P,\quad D_0=Y-\bar F\bar G .
 \end{gathered}
$$
Here $P\in V$, $W=[J]_+$ and $B\in\mathcal U$ by
[HIGH-PAIR-44 §§3,6](HIGH-PAIR-44.md). All barred quantities and
derived polynomials are bounded. Indeed $G$ through 13, its
twelfth slot and $W$ are bounded as in CUBE-ENDS-44 §2.
Subtract $sR$ and $b$ separately. This holds the eighth
and constant entries bounded without changing either class.
The three remaining low entries of $\bar G$ are bounded by
projected multiplication by $-L$ with determinant $\pm h$.
The degree bounds on $N,C,D_0$ are $18,19,19$.

First suppose $|s|\to\infty$. Write
$\epsilon=1/s,\ \omega=s/b,\ \theta=s^2/b$. Both
$\epsilon,\omega$ tend to zero. Multiplying the factors gives
$$
    D_0\equiv sC+bN+s^2B-sb WR\pmod V .
$$
Put $\mathcal L(A)=[RA/\bar G]_+$. This map sends $\mathcal U$
into $E$, since its image there has order at most four with
missing third slot. Also $WR=P-\mathcal L(N)$.
We obtain the two constraints
$$
 \begin{aligned}
        N+\omega C-\epsilon\omega D_0&\in\mathcal U,\\
        N+\theta(B-\mathcal L(C))+
            \omega(C+\mathcal L(D_0))-\epsilon\omega D_0
                                    &\equiv0\pmod V .             \tag{1}
 \end{aligned}
$$
The first follows since $WR\in\mathcal U$. To get the second,
substitute the first into $-sWR$ modulo $V$. This use of
$\mathcal U$ where the constant is not an old shift of bounded
relative size is essential.

In the limit $N\in\mathcal U$. Moreover
$N_{18},N_{17},N_{15}=O(\omega)$. Therefore
$J_{-2},J_{-3},J_{-5}=O(\omega)$ by
$J-W=N/\bar G+O(X^{-21})$, and $R-H=O(\omega)$ by
HIGH-PAIR-44 (17). The nineteenth row gives
$$
          \operatorname{res}(NR/\bar G)
                   =\operatorname{res}(JR)=\epsilon(D_0)_{19}.
$$
At the limit, among $\Pi_6,HE,H^2$ in $\mathcal U$ only $H^2$
contributes, by $\operatorname{res}(H^3/\bar G)=h$. Here
$\bar G/H^2=L+c_G+O(X^{-2})$ with the notation of HIGH-PAIR-44.
Hence $N_{16}\to0$. The limiting $N$ has order at most twelve
and misses eleven.

At the limit $\bar G-S$ thus has order at most eight with missing
seventh slot, by $\bar G^2 W=Y-D_0-N\bar G$. Expanding
$\bar F=[WS-W(\bar G-S)]_+$ up to an additive constant gives
the three high reductions of LOG-CONE-44 §5. Consequently
$H=[(Y/L^3)^{1/4}]_{>0}-\eta\psi$. Also
$\operatorname{res}(S/H)=\operatorname{res}(WS/H)=0$.
For the latter use $2WS=2\bar F-N$ modulo constants and
strictly negative terms. Thus $f_1=f_2=0$.

If $|\theta|\to\infty$, divide the second equation of (1)
by $\theta$. It requires $B\equiv\mathcal L(C)\bmod V$
at the limit, where the right hand side has degree at most
seven. At this point $R=H$ and $P-WH$ is constant since
$[HN/\bar G]_+$ has order zero. Therefore the row 16 of
$\bar G-H^2W$ vanishes, giving $a_0=0$. Also its entries on
$HX^2,HX$ after removing the twelve are zero. They are exactly
the pair $p=(x,y)$ of [LOG-MARK-44 §1](LOG-MARK-44.md), as
$\bar G-S$ only has order eight. At $f_1=f_2=a_0=0$ this
pair is generically nonzero by the independent rows $Y_{34}$
and $Y_{33}$ in LOG-MARK-44 §2. This rules out the rate.

## 2. Passage to the common logarithmic coordinates

Now $\theta$ stays bounded and
$$
               \widehat G=G-sH-b=\bar G+s(R-H)
$$
is bounded, since $s(R-H)=O(\theta)$. This is also true with
bounded $s$. For the rest of this proof use the symbols
$J,P,N,B,C,D_0,\mathcal L,\ell$ **of LOG-CONE-44 §6**, with
$H,\widehat G$ in place of $R,\bar G$. In particular $P$
need no longer be old. Let $z=1/s,\ \tau=s^3/b$ when $s$
is unbounded. In (9) there, the first line is
$$
 \pi\big(N+\theta B+\theta z C^--\theta z^2 D_0^-+
               \theta\mathcal L(C^-)-\theta z\mathcal L(D_0^-)\big)=0 .
                                                                    \tag{2}
$$
If $\theta\to0$, the limiting solution is exactly the one in
LOG-CONE-44 §5 with $\widehat G_8=S_8$. Indeed $\pi(N)=0$,
and the high reductions and two residues are unchanged.
The remaining scalar equation in (9) reads
$$
      \operatorname{res}(Y/\widehat G)+
           \tau\big(\ell(B)+z\ell(C^-)-z^2\ell(D_0^-)\big)=0.     \tag{3}
$$
Its two coefficients tend to $2\Phi,-h a_0$. Hence either
the end is ordinary, or $\tau\to0,\ \Phi=0$, or
$|\tau|\to\infty,\ a_0=0$. The two coefficients do not vanish
together on a general target. In each exceptional case the
limiting pencil classes are still those of LOG-MARK-44 since
the $P/z$ correction modulo $V$ tends to zero by (8) of
LOG-CONE-44 and (2).

For bounded $s$ use (5) of LOG-CONE-44 §5 instead, absorbing
$sH$ in its bounded representative. This gives the same
limiting classes and $\Phi=0$.

## 3. Excluding markings at the two exceptional rates

There is no finite limiting mark at the exceptional points of
§2. Indeed $\Phi=0$ and $a_0=0$ are each independent of a
finite limiting marking by LOG-MARK-44 §2. At the zero of the
first square the two mixed entries are $-4q$ with both entries
nonzero at these isolated points. An unbounded difference there
cannot be silently specialized to a finite one. Use the two
homogeneous equations of [REAL-MARK-WINDING](REAL-MARK-WINDING.md),
which every true position satisfies. A zero at that location
would already require $ij\det(k,q)=0$, generically excluded.

Here is a uniform test at infinity. Use the pairs
$k=(U,D),p=(x,y),q=(i,j)$ of LOG-MARK-44 and write
$$
               w(a)=a-(Da_1+Ua_2)k/h .
$$
With $\nu$ the last two entries of the actual cross coefficient,
its second entry denoted by $r$, the following rules out an
infinite limiting mark. Suppose for some signed scale $\rho\to0$
we have $r,\nu=O(\rho)$ and
$\det(\nu,w(q))/\rho$ tends to a nonzero number.
Indeed in the reciprocal trial position $x'$ the degree-seven
pair of [LOG-WINDING §3](LOG-WINDING.md) has
$$
 \begin{gathered}
        F_1(1,0)=-8\det(\nu,w(q))+o(\rho),\quad F_2(1,0)=O(\rho^2),\\
        \partial_{x'}F_2(1,0)\to16(\|w(q)\|^2+\det(k,q)^2)>0 .
 \end{gathered}
$$
A common zero tending to this point would have $x'=O(\rho^2)$
and then cannot solve the first equation. This uses just the
quadratic and linear coefficients of the trial six-vector,
so also works when the smaller coefficients approach their
limits at a different rate.

* If $\tau\to0$, take $\rho=1/b$. Equation (4) of
  [LOG-PAIR-44](LOG-PAIR-44.md) gives
  $\mathcal T(J)/\rho\to\mathcal T(2WS)$, where
  $\mathcal T$ reads slots $-2,-3,-5$.
  The map from $Y_{18},Y_{17},Y_{15}$ to these three entries
  is triangular with unit diagonal. The linear conversion
  (17) of HIGH-PAIR-44 onto $(r,\nu)$ is invertible. Thus the
  nonzero determinant test holds generally at all these points.
  For bounded $s$ the same argument uses
  $J'=Y/(\widehat G+sH)^2$ and the exact relation
  $\mathcal T(J')=\mathcal T(Y/(\widehat G+sH))/b$ from
  LOG-CONE-44 (5). At the limit the extra term of
  $W(S-\widehat G-sH)^2/(\widehat G+sH)$ has zero
  $\mathcal T$: the only possible contributions are from
  $s^2 W H^2/S$ and a term starting at $-4$ with missing
  $-5$. Since $S/H^2=L+n+O(X^{-4})$ with missing $-5$
  in the correction, the first term also contributes zero.
* If $|\tau|\to\infty$ and $\theta\to0$, take
  $\rho=\tau/b=s^3/b^2=\theta^2/s$. The same equation gives
  $\mathcal T(J)/\rho\to (x,y,-ex-dy)$ by
  [LOG-INFINITY-DEGREE §2](LOG-INFINITY-DEGREE.md).
  Indeed $\mathcal T(HB/\widehat G)$ at this point is
  $-\mathcal T(WH^3/S)$. The conversion now gives
  $\nu/\rho\to-w(p)$ and
  $\det(w(p),w(q))=(1-2UD/h)\det(p,q)\ne0$ by the free
  data at $a_0=0$.

This excludes the exceptional rates. At ordinary points the same
tests with their required zeros and the corresponding unique
implicit lifts are precisely those in LOG-END-FLUX §2.

## 4. A further pencil line at $a_0=0$

It remains to let $t=\theta/2$ approach a finite nonzero value.
The limiting system from (2),(3), multiplying (3) by $z/(2t)$,
is
$$
       \pi(N+2t B+2t\mathcal L(C^-))=0,\qquad \ell(B)=0 .          \tag{4}
$$
The high reductions and residues remain in force. Rows
$18,17,15$ first set the corresponding slots of $N$ to zero.
Thus $\widehat G-S$ has order at most twelve and misses eleven,
and $\widehat F-[WS]_+$ has order at most sixteen and misses
fifteen. The high reductions give the same $H$ as in §1.
Here $P-WH\in E$, and
$\ell(B)=-ha_0$ since
$\operatorname{res}(H^2(P-WH)/\widehat G)=0$.
Thus $n=c$ in the notation of LOG-CONE-44 and $B$ has order
at most twelve. Rows $16,14,13$ now make $\widehat G-S$ of
order at most eight. In particular $P-WH$ is constant.
Put
$$
  U_*=\widehat G-H^2W,\qquad R_*=[([S]_+-H^2W)/W]_+ .
$$
Then $\mathcal L(C^-)\equiv[N/W]_+\bmod V$. Indeed
$C=HN-\mathrm{const}\cdot\widehat G$ and
$(H^2/\widehat G-1/W)N$ has order at most zero.
Dividing (4) by $W$ and taking polynomial part therefore gives
$$
 \mathcal L(C^-)\equiv-2tR_*,
 \qquad N\equiv-2tU_*+4t^2 R_*\pmod V .
$$
Here dividing $V$ by $W$ gives polynomial parts in $V$, and
dividing any polynomial of order at most six gives an element
of $E$. Also $N\equiv-2[W(\widehat G-S)]_+\bmod V$, so
$\widehat G\equiv[S]_++t R_*\bmod V$.
Since $R_*$ has order at most eight and misses seven, the two
residues now impose exactly $f_1=f_2=0$ in that order. For
the second use $\widehat F\equiv[WS]_++N/2$ modulo $V$ and
the displayed expression using $U_*$.

These limiting eliminations have invertible pivots. After
$16,14,13$ solve rows $11,10,9,7$ successively for the
coefficients at $7,6,5,3$ of $\widehat G$, with the same
pivots $-2$ as in LOG-CONE-44 §5. The extra terms above use
only entries already solved at each step. At $6,5,3$ solve
for $4,2,1$ by the same projected multiplication by $-2L$.
The terms from the changes in $U_*$ at $4,2,1$ are old, as
are their contributions to $\mathcal L(C^-)$. The last three
conditions $a_0=f_1=f_2=0$ have independent target pivots
$Y_{35},Y_{31},Y_{27}$, and the feet are isolated and regular
for general data. In particular the other free entries of
LOG-MARK-44 §2 are still independent there. The implicit
function theorem gives the actual full weak families locally
in $z,t$ on both signs of $z$ for every $t\ne0$. Conversely
every sequence under consideration has precisely these local
charts available near its limiting point.

Define $G^\circ=[S]_+-\operatorname{res}(S)\psi/h$,
$F^\circ=WG^\circ$ and $U^\circ=G^\circ-H^2W$.
The **limiting classes of the actual factors** are
$$
       G_t\equiv G^\circ+tR_*,
          \qquad F_t\equiv F^\circ-tU^\circ-3t^2R_*\pmod V .        \tag{5}
$$
In fact $P/z\equiv N+2tB$ at the limit by LOG-CONE-44 (8),
so $F_t\equiv W\widehat G-2tU_*$. Now
$W\widehat G\equiv[WS]_+-N/2$ and $[WS]_+\equiv F^\circ$.
This accounts for the old shift even though $P$ away from
the limiting point need not belong to $V$.

## 5. All positions on this line

Write $p=(x,y),\ q=(i,j)$, $b_0=(B_1,B_2)$ and $B_3$
as in LOG-MARK-44 §1. For any pair $a$ put $a_3=Da_1+Ua_2$.
The entries of $R_*$ on $LX^2,LX,X^3$ are $(p,p_3)$ by
division. Thus the last three entries of the class of $G_t$
are $(q+tp,q_3+tp_3)$. Equation (4) of LOG-PAIR-44 gives
$$
   \mathcal T(J)=4t^2z(x,y,-ex-dy)+O(z^2),\quad
   \nu=-4t^2z w(p)+O(z^2),\quad r=O(z).
$$
For the first relation use
$HB/\widehat G=U_* /(HW)$ through those slots, up to an
invisible multiple of $1/W$. Replacing $U_*$ by $[S]_+-H^2W$
does not change them. Thus
$$
   \det(\nu,w(q+tp))=
             -4t^2z(1-2UD/h)\det(p,q)+O(z^2).
$$
The tests of §3, now with $q+tp$ in place of $q$, exclude
an infinite limiting mark. Also $\delta=-8z\Phi/h+O(z^2)$
by row 19 and HIGH-PAIR-44 (18). Both leading signs are
independent of the sign of $t$ at a fixed foot and sign of $z$.

For finite trial position $\lambda$ write
$$
 \begin{gathered}
 m=q-tp,\quad v_\lambda=\lambda p+2m,\qquad
 b_\lambda=b_0+(\lambda-t)q+t(\lambda-3t)p,\\
 c_\lambda=B_3+(\lambda-t)q_3+t(\lambda-3t)p_3 .
 \end{gathered}
$$
The six-vector of the square test is exactly
$$
     (\lambda^2,\ -2v_\lambda,\ -4b_\lambda,\ 2xy-4c_\lambda).     \tag{6}
$$
This follows by substitution of (5), since the two mixed
entries of $F_t$ change by $-tp$ and the three low entries
of the pencil change by $-t(q,q_3)+t(\lambda-3t)(p,p_3)$.
At $\lambda=0$ the vector $m$ never vanishes because $p,q$
are independent. A true or limiting mark there would require
$X=0$ and $F_2=0$ in the notation of REAL-MARK-WINDING.
This would require one entry of $m$ to vanish together with
another independent linear condition on $b_0$, or $m$
parallel to $k$ together with $UD=2h$. Thus it is absent
for every $t$ at a general foot. This rules out escaping
input differences at this zero square too.

At $\lambda\ne0$ the first three square conditions solve
the leading and two low difference entries. Writing $a$ for
the quartic one, the remaining conditions are
$$
 \begin{aligned}
       0&=b_\lambda+ap/2+a m/\lambda-a^2 k/4,\\
       0&=c_\lambda+(xm_2+ym_1)/\lambda+
                                 2m_1m_2/\lambda^2-a^2 h/4.       \tag{7}
 \end{aligned}
$$
Each solution is generically simple in $t,\lambda,a$ by
the three independent labels $b_0,B_3$. The exceptional false
zero with $v_\lambda=0$ and vanishing auxiliary vector $B_*$
of REAL-MARK-WINDING needs four conditions with just two
position and line variables, using the free $q,b_0$.

No two distinct solutions occur at one $t$ generically.
For the vector equation the coefficients at $q,p$ are
$\lambda-t+a/\lambda$ and $a/2+t(\lambda-a/\lambda-3t)$.
If $a$ is the same these determine $\lambda$ since $t\ne0$.
For two distinct squares of $a$ the differences of the three
equations solve uniquely for $k,h$. The two choices and $t$
give only five variables while the differences and one set
of equations have six independent pivots. For opposite
nonzero $a,-a$ the two vector differences instead require
$\lambda-\lambda'=-a/(2t)$ and
$1/\lambda+1/\lambda'=1/(2t)$. These two conditions leave
dimension at most two before prescribing the three labels
$b_0,B_3$. This excludes that case as well. At $t=0$ itself
there are no marks by independence of $a_0=0$ from the mark
condition. Thus every mark supplied by (7) gives exactly one
end per sign of $z$, by the implicit function theorem.
At such a mark both entries of $m$ and $\det(m,k)$ are
nonzero generically by the same free-label argument.

## 6. The two ends of the line give the same degree

Use (6) in the unmarked projective pair of REAL-MARK-WINDING.
Its homogeneous degree-seven form has an automatic common
factor at infinity. Remove it. The resulting pair has degree
six, with strictly positive second entry at infinity, since
$$
  [\lambda^6]F_2=
        16\big(\|w(q+tp)\|^2+\det(k,q+tp)^2\big)>0.
$$
Let $D(t)$ denote the projective degree of the divided pair
away from its events. It jumps by two with sign at each
simple mark of (7), and only there. It is continuous across
$t=0$ because the family (6) is defined there without division.

We prove $D(t)=0$ for sufficiently large $|t|$ of either sign.
This calculation can be done directly on a quartic. Use
$$
     J_0=\lambda(xm_2+ym_1)+2m_1m_2,\qquad
     C_\lambda=b_\lambda-c_\lambda k/h .
$$
The auxiliary scalar and vector of REAL-MARK-WINDING and its
first determinant are
$$
 \begin{aligned}
 J'&=4(\lambda^2 c_\lambda+J_0)/h,\qquad
 B'=-4\lambda^2 C_\lambda+4J_0 k/h,\\
 X/8&=\lambda^2\det(v_\lambda,C_\lambda)
                          -J_0\det(v_\lambda,k)/h .
 \end{aligned}
$$
At $\lambda=t u'$ the limit of $X/(8t^5)$ is
$$
            (u')^2(u'-2)(u'-3)\det(p,w(p)).
$$
At bounded $\lambda$ the limit of $X/(8t^3)$ is
$$
                 \det(p,k)(4xy-6p_3\lambda^2)/h .
$$
The coefficients needed here are nonzero by generality.
There are two simple large roots at $2t+O(1),3t+O(1)$
and two bounded roots, which may be nonreal.
At each real root the second entry of the pair is positive.
Indeed it has the sign of $Y_*=\|B'\|^2-4J'\|v_\lambda\|^2$
by REAL-MARK-WINDING (4). At the first large root
$\|B'\|\asymp |t|^4$, $J'=O(t^4)$, $v_\lambda=O(1)$.
At the other one $\|B'\|\asymp |t|^3$ because
$C_\lambda/t$ is $2w(q)$ plus a bounded multiple of $w(p)$
and an $o(1)$ term, and $w(p),w(q)$ are independent.
Here $J'=O(t^3)$ and $v_\lambda=O(t)$. At a bounded real
root, $J'/t^2\to0$ by the limiting quadratic and
$B'/t^2\to12\lambda_{\rm lim}^2p\ne0$.
The projective degree is therefore zero: the signed crossings
at the successive real zeros of the quartic cancel, and none
occurs at infinity. In particular each half-line has at least
$|I|$ real marks if $I$ is the value of LOG-MARK-44 (5)
at this foot, since $D(0)=-2\operatorname{sgn}(h) I$ by
[LOG-WINDING](LOG-WINDING.md).

## 7. Passing to actual ends with their orientations

For fixed $t\ne0$ on either side of a crossing, the unmarked
degree at small nonzero $z$ has the extra turn from infinity.
By §5 and the reciprocal calculation of LOG-WINDING this is
$$
             -\operatorname{sgn}\big(z(1-2UD/h)\det(p,q)\big).
$$
Indeed $F_1(1,0)$ starts with
$32t^2 z(1-2UD/h)\det(p,q)$, $F_2(1,0)=O(z^2)$ and
the reciprocal derivative of $F_2$ is positive.
At an event the tiny excluded interval when $\delta<0$
does not affect the first-mark level: the value of $X$ at
zero in (6) is nonzero there. Thus the actual level is the
average of the two adjacent values of $D$ plus this same
extra turn. This uses the values of the **limiting** step
function for each fixed $t$. No uniformity as $|t|\to\infty$
at fixed $z\ne0$ is needed.

For the orientation use the determinant calculation of
[LOG-END-FLUX §3](LOG-END-FLUX.md) with the following changes.
The thirteen projected rows are multiplied by $-1/b$.
In (3) row 19 is multiplied by $z/(2t)$. Their combined
sign is $-\operatorname{sgn} z$. The change
$(s,b)\mapsto(z,t)$ has positive determinant $1/(2b^2)$.
The remaining limiting pivots of §4 are triangular with
nonzero diagonal of constant sign at this foot for either sign
of $t$. Consequently, for one fixed sign of $z$,
the orientation on the weak surface relative to $(t,z)$
has one constant comparison sign on both half-lines.
At a mark the outgoing orientation is therefore the jump sign
of $D(t)$ times a fixed sign for this foot and this side.
The comparison in REAL-MARK-WINDING §4 involves only the
fixed sign of $h$.

At any specified even level, sum the signed jumps through
that level, just as in LOG-END-FLUX §4. The contribution at
$t=0$ cancels because $D$ has the same limit from both sides.
The two unbounded limits agree by §6 and the extra turn is
the same on the two half-lines. Thus the total is zero at
each level. The sign of $\delta$ at the ends is fixed by
the sign of $z$ and the foot by §5. This proves the second
part of the theorem.

[Exact checks](check_dominant_ends.py) and their
[replay](dominant-ends-replay.txt) cover the limiting equations,
both quartic scales and the orientation factors. The compactness
exclusions and the all-target generic arguments are classical.
