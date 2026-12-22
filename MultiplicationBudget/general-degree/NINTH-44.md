# Two products with common leading term at a ninth-power correction

This is an ordinary-ball result for **seven** real products. It uses
no comparison between budgets.

Let $Q=X^4+aX^2+bX+c$ be monic and centered, let $D\ne0$ be real,
and set
$$
 E=\langle 1,X,X^2,X^4\rangle,\qquad Y_0=Q^{11}+D Q^9+E_0,\quad E_0\in E.
$$
For any centered monic degree-44 target $Y$ put
$$
 \eta=[X^3]\big(Y\bmod Q\big),\qquad \rho=\|(Y-Y_0)\bmod E\|
$$
in any fixed coefficient norm. The discarded space lies in the
kernel of $\eta$, and $\eta(Y_0)=0$.

**Theorem.** There are constants $c_*,\epsilon>0$ such that
$$
 0<|\eta|<\epsilon,\qquad \rho\le c_*|\eta|^\beta                 \tag{1}
$$
imply that $Y$ has a regular exact seven-product program. Here and
below regularity means a smooth local inverse of the real program
map, with surjective output differential. The exponents and
resulting volume estimates are as follows.

| quartic | $\beta$ | fraction outside the regular exact image in a ball of radius $r$ at $Y_0$ |
|---|---:|---:|
| $Q\ne X^4$ | $8/9$ | $O_{Q,D}(r^{1/8})$ |
| $Q=X^4$ | $31/33$ | $O_D(r^{2/31})$ |

In particular all such centers have ordinary volume density one.
Each direction with nonzero cubic remainder has a neighborhood
of directions giving regular exact programs for small steps of
either sign. The center itself is attainable. After $X^2,X^4$,
form $Q^2,Q^4,Q^8,Q^8(Q^2+D)$ and multiply the last by $Q$.

For the volume claim integrate along the independent coefficient
of $X^3$. A possible miss must have $|\eta|\le C r^{1/\beta}$.
The same bounds hold in full coefficient space by smooth leading
normalization and translation to center, with bounded Jacobians
on small compact neighborhoods. For directions before normalization
one must test the differential of the normalized remainder. At a
center without an added readout, infinitesimal leading normalization
and translation change the direction by a combination of $Y_0$ and
$Y_0'$, both divisible by $Q$. With an added readout the translation
can contribute a cubic. Constants can be chosen uniformly on compact
sets with $D\ne0$ in either of the two quartic cases.

The pure eleventh-power theorem is in
[QUARTIC-POWERS-67](QUARTIC-POWERS-67.md).
The new feature here is a nonzero lower pure power held fixed
as $\eta$ goes to zero. The leading coefficient of the rescaled
target goes to zero. We let both middle products acquire common
leading term $TH$, and retain three rows by division before taking
the limit. A further calculation ensures the fourth product still
works when its usual denominator vanishes at the limiting inverse.

## 1. An end-gate chart with a vanishing leading coefficient

Use the multiplication table
$$
 U^4=\mu Z+A U^2+B U+C,\qquad [4i+j]=[Z^i U^j],\quad 0\le j<4 .
$$
In this section the desired output $Y_*$ has leading slot 44
equal to $\gamma\ne0$ and slot 43 zero.
Put $D_i=[44-i]Y_*/\gamma$ for $i=2,3,4,5$. Reserve $D_4$
for the end. With free prefix parameters $(h,b_1,j_1,k,v)$ use
the seven-product prefix of
[QUARTIC-POWERS-67](QUARTIC-POWERS-67.md),
$$
 \begin{aligned}
 d&=(D_2-4h)/3,\qquad e=(D_3-4v)/3,\\
 w&=hv+(D_5+3de-D_2D_3)/4,\\
 H&=Z^2+(hU^2+vU)Z+wU^3,\\
 T&=Z^3+\big((h+d)U^2+(v+e)U\big)Z^2\\
   &\qquad+\big((w+he+vd)U^3+b_1U^2+j_1 U\big)Z+kU^3 .
 \end{aligned}
$$
At physical scale these are available after four products whenever
$$
                     g=w-he-vd+2de\ne0 .                         \tag{2}
$$
We will initially use the polynomial formulas for $H,T$ even at
$g=0$. For $D_2=D_3=D_5=0$ the denominator is $77hv/9$.

Let $\mathcal E=(Z,U^2,U,1)$ and $\mathcal V=(T,H,\mathcal E)$.
For $i=1,2$ choose
$$
 S_i=d_iH+e_i Z+p_iU^2+q_i U,\qquad R_i=r_i Z+u_i U^2+l_i U .
$$
Introduce two real parameters $m\ne0,t$ and use products five and six
$$
 \begin{aligned}
 \tau_1&=(1-t)\gamma/m,\qquad \tau_2=-t\gamma/m,\\
 P_i&=(T+S_i)\big(\tau_i T+(1-d_i\tau_i)H+R_i\big)\\
    &=V_i+\tau_i\Omega_i,\qquad
 V_i=(T+S_i)(H+R_i),\quad \Omega_i=(T+S_i)(T-d_iH).
 \end{aligned}                                                     \tag{3}
$$
The last line is for analysis. Only $P_1,P_2$ cost products.
For arbitrary linear combinations $E_F,E_G$ of $\mathcal V$, set
$$
 \begin{aligned}
 G&=tP_1+(1-t)P_2+E_G,\qquad \xi=D_4-[40]\big(T^2G\big),\\
 F&=m(P_1-P_2)+E_F+\gamma\xi G,\\
 Y_{\rm out}&=FG+r_0T+s_0H\pmod{\mathcal E}.
 \end{aligned}                                                     \tag{4}
$$
The only last product is $FG$. All scalar choices are allowed
to depend on the target. For the analysis write
$$
 F^0=m(V_1-V_2)+E_F,\quad
 \Omega=(1-t)\Omega_1+t\Omega_2,\quad
 K=\Omega G+\xi G^2 .
$$
Thus $Y_{\rm out}=F^0G+r_0T+s_0H+\gamma K$ modulo the free readout.

Here are the slot checks. Both $V_i-TH$ and $\Omega_i-T^2$ are of
degree at most 16 in the slot filtration and have zero slot 15.
Indeed in the second difference the terms $d_iTH$ cancel identically.
The remaining possible degree-16 terms come from $TZ,H^2$, each
missing slot 15. Consequently $G-TH$ and $F^0$ have the same bounds.
In particular $[20]G=1$ and $[19]G=0$. No reduction by the table
can raise degree or lower it by just one. Hence the upper slots at
drops 2, 3 and 5 of $Y_{\rm out}/\gamma$ are those of $T^3H$,
which are $D_2,D_3,D_5$. Slot 40 is $\gamma D_4$ before division.
For $i=38,37,35$ we have the **exact** identities
$$
                [i]Y_{\rm out}=\gamma[i]\big(T^2G+\xi G^2\big).           \tag{5}
$$
In fact $F^0G$ and $(\Omega-T^2)G$ have degree at most 36 and no
slot 35. This explains why division in just these three rows is
legitimate even with the leading scalar tending to zero.

Use the three divided rows followed by the 32 rows in decreasing
order from 36 to 3 omitting 35 and 4. There are 35 variables,
in the following order with zero-based indices.

| indices | variables |
|---|---|
| 0 through 4 | $h,b_1,j_1,k,v$ |
| 5 through 11, 12 through 18 | coefficients of $S_i,R_i$ in the order displayed |
| 19, 20 | $m,t$ |
| 21 through 26, 27 through 32 | $E_F,E_G$ in $\mathcal V$ |
| 33, 34 | $r_0,s_0$ |

These equations extend smoothly to $\gamma=0$ at $m\ne0$.
For nonzero $\gamma$ an invertible 35-row derivative suffices
for a local inverse once (2) holds. The four $D_i$ are read
directly from independent upper slots, and the last four free
readouts restore the discarded rows. All coordinate changes at
fixed physical scales are invertible.

## 2. A guarded limiting inverse

Set $\gamma=D_2=D_3=D_4=D_5=0$. Require the three divided rows
to be zero, and the other rows to agree with
$$
                       Z^9+zU^3,\qquad z\ne0 .                    \tag{6}
$$
The limiting equations are directly polynomial. In (4) use
$P_i=V_i$ and $\xi=-[40]\big(T^2G\big)$. The three extra rows from (5)
must be kept.

Write $\bar r=t r_1+(1-t)r_2$, and likewise $\bar u,\bar l$.
Define
$$
 J_*=\bar u\left(2\bar l-\frac{14}{3}\bar r v\right)
        +v^2\left(\frac{70}{27}\bar r v-\frac73\bar l\right).      \tag{7}
$$

**Limit lemma.**

* At $\mu=0$, for each $(A,B,C)$ with
  $\max(|A|,B,|C|)=1$ and $B\ge0$, one can choose a nonzero $z$
  and a nonsingular real inverse to (6) satisfying
  $m v\ne0$ and $(h,J_*)\ne(0,0)$.
* For $U^4=Z$, take $z=1$. Here one can require $m v h\ne0$.

The first assertion is verified by the finite closed cover in §5.
Only finitely many values of $z$ are used. The second has a separate
single-box proof over ordinary univariate polynomials.

## 3. Recovering the fourth product

A regular inverse of the auxiliary equations at $h=0$ would
leave a genuine issue for pointwise lifting. We prove that the
second alternative in (7) resolves it.

First set $h=D_2=D_3=D_5=0$, allowing arbitrary $\mu,\gamma,D_4$.
The relations
$$
 [18]G=[15]G=0,\quad [17]G=2v/3,\quad
 [11]F^0=-v[14]F^0/3
$$
follow from (3). In detail, now $H=Z^2+vZU$,
$T=Z^3-vZ^2U/3+b_1ZU^2+j_1ZU+kU^3$.
The contribution to slot 14 of $F^0$ comes from the $U^2$
part of $R_1-R_2$ times $Z^3$. Its slot 11 comes from that
same difference times $-vZ^2U/3$. The terms in $G-TH$ have
no slot 15. Multiplying gives
$$
            [31]\big(F^0G\big)-\frac v3[34]\big(F^0G\big)=0 .                    \tag{8}
$$

Now impose the limiting equations at $\mu=0$ and $h=0$. The
three divided rows say
$$
 \begin{aligned}
 3b_1+\bar u-2v^2/3&=0,\\
 3j_1+\bar l-7\bar r v/3&=0,\\
 3k+b_1v-\bar u v+8v^3/27&=0 .
 \end{aligned}
$$
Expanding $K$ in the two additional slots after these substitutions
gives
$$
                  [31]K-\frac v3[34]K=-\frac23 J_* .             \tag{9}
$$
The calculation uses $\Omega$, including its terms below $T^2$.
The [symbolic check](ninth44_symbolic.py) starts from the two
unexpanded products and reduces in $U$ with symbolic $A,B,C$.

Consider a sequence in the implicit neighborhood converging to
such a limiting inverse with $vJ_*\ne0$. Suppose $\gamma\ne0$,
$$
 |D_2|+|D_3|+|D_5|+|[31]Y_*|+|[34]Y_*|=o(|\gamma|).                \tag{10}
$$
If $g=0$ along a subsequence, then
$77hv/9=O(|D_2|+|D_3|+|D_5|)$, so $h=o(|\gamma|)$.
By (8) and smooth dependence, the left side of (8) is then
$o(|\gamma|)$ even at the perturbed parameters. Subtract $v/3$
times slot 34 from slot 31 of $Y_{\rm out}=Y_*$. Divide by
$\gamma$. Equation (10) forces the left side of (9) to tend
to zero, contradicting (7) and (9). Thus the fourth product
is valid for all sufficiently small physical scales. At any
limiting inverse with $hv\ne0$ this already follows by continuity.

## 4. Scaling at the actual target

Write
$$
 Y=Q^{11}+D Q^9+\sum_{i=0}^{10}\sum_{j=0}^3 c_{ij}Q^iX^j .
$$
Here $c_{10,3}=0$, $c_{03}=\eta$, and all nonfree entries
are $O_Q(\rho)$ by triangular change of basis.

For $Q\ne X^4$ choose $\sigma$ by
$$
 |\sigma|^{-1}=\max(|a|^{1/2},|b|^{1/3},|c|^{1/4}),\quad
 (A,B,C)=(-a\sigma^2,-b\sigma^3,-c\sigma^4),\qquad B\ge0 .
$$
With $z$ from the limit lemma take the real ninth root
$$
 \lambda^9=\frac{\eta}{D\sigma^3 z},\qquad
 Z=Q/\lambda,\quad U=\sigma X,\quad
 Y_*=\frac{Y}{D\lambda^9},\quad
 \gamma=\frac{\lambda^2}{D},\quad \mu=\sigma^4\lambda .          \tag{11}
$$
This handles both signs of $D$ and $\eta$. Slot 3 is $z$.
The centered main terms are $\gamma Z^{11}+Z^9$.
The other nonfree errors are
$c_{ij}\sigma^{-j}\lambda^{i-9}/D$. In the undivided low
rows their maximum is $O_{Q,D}(\rho|\lambda|^{-8})$.
The largest error in the $D_i$ and the three divided rows
is $O_{Q,D}(\rho|\lambda|^{-3})$. The five entries in (10)
are $O_{Q,D}(\rho|\lambda|^{-2})$ and hence $o(|\gamma|)$
when $\rho=O(|\lambda|^8)$.

To see the constants in (1) rigorously, a failure for all
$c_*,\epsilon$ would give counterexamples with both tending
to zero. Then $\rho=o(|\lambda|^8)$, so every scaled row
converges to the limiting right side. Apply the ordinary
implicit function theorem at the certified solution, allowing
the table parameters and top slots to vary. Its derivative
stays invertible. By §3 the denominator does not vanish at the
physical solutions. Formulae (3) and (4) therefore give the
desired program, a contradiction. For compact sets of $Q,D$
one can first pass to a convergent subsequence of the normalized
parameters, then choose $z$ for the limiting face point.

For $Q=X^4$ put $s=|\eta/D|^{1/33}$, $\lambda=s^4$,
$U=\operatorname{sgn}(\eta/D) X/s$ and $Z=U^4$. Again use
$Y_*=Y/(D\lambda^9)$, $\gamma=\lambda^2/D$. Slot 3 is 1.
Nonfree low rows other than 3 start at 5 and have errors
$O_D(\rho s^{-31})$. Errors in the divided rows and upper
parameters are $O(\rho s^{-9})$. The same argument with
$\rho=o(s^{31})$ applies using the second limit inverse.
Here (2) holds by continuity.

These arguments prove (1) and the ordinary-ball estimates.
The bound leaves a thinner slab around $\eta=0$. No conclusion
about full degree-44 density or other fixed lower powers follows
from the limit lemma alone.

## 5. Exact verification

The file [ninth44.txt](ninth44.txt) uses the square convention
of [QFACE-CERTIFICATE](QFACE-CERTIFICATE.md). Each line consists
of face, two lower coordinates, side length on the grid of 1024,
then 36 dyadic entries in units of $2^{-50}$. Entries 0 through
34 are the proposed center from §1. Entry 35 fixes $z$, which
is nonzero and is never a differentiation variable.

| $C=1$ | $C=-1$ | $B=1$ | $A=1$ | $A=-1$ | total |
|---:|---:|---:|---:|---:|---:|
| 134 | 188 | 289 | 230 | 137 | 978 |

The [driver](ninth44.py) checks the covered areas and disjoint
interiors. The [35-variable equations](ninth44.cpp) use the
existing integer arithmetic and inclusion proof from
[QFACE-CERTIFICATE](QFACE-CERTIFICATE.md). In particular a
degree-eight bivariate polynomial predicts an inverse over each
square. The remainder bound gives a strict box self-map on
complex polydisks, proving a real zero with nonsingular derivative
by the argument there. For the new upper rows, if
$a_*=[40]\big(T^2G\big)$, differentiate $T^2G-a_*G^2$ by forming
$$
 L=2TG\,dT+(T^2-2a_*G)dG
$$
and taking $L-G^2[40]L$. The slot $[40]\big(G\,dG\big)$ is zero since
$[20]G$ is constant and $dG$ has degree below 20.

The signed margins are for $m,v$ and either $h$ or $J_*$.
For the latter, evaluate (7) at the predictor in series
arithmetic. Subtract its total nonconstant variation and the
bounds on terms of degrees one and higher in the error variables.
These use the same product of nonnegative triples as in the
inclusion test. The new largest integer multiplier in this
calculation is 70 and uses the wider accumulator. The last guard
subtraction has at most three negative terms bounded by $2^{61}$
each, within signed 64 bits. The driver also supports the
overflow and undefined-behavior trap run.

The [physical check](ninth44_physical.py) uses ordinary rational
univariate polynomials and repeated division to check 240 instances
of the slot identities, with nonzero scales and both signs of
the leading scalar. Its separate proof for $U^4=Z$ uses a
280-bit ball computation. Each variable occurs with degree at
most eight in a row since $H,T$ have separate coordinate degree
one, each product $V_i$ has at most two, and $[40]\big(T^2G\big)G^2$
has at most eight. The centered derivative formula on the nine
nodes $0,\pm1,\ldots,\pm4$ is thus exact. On the real box of
radius $2^{-128}$ the preconditioned residual is below one
quarter of the radius and the Newton map has derivative norm
below $1/4$. The three strict margins exceed $1/10$.

Reproduce in this directory with Python 3.10 or newer, python-flint,
SymPy and a C++17 compiler supporting signed 128-bit integers.
The trap run uses Clang.

~~~text
python -B ninth44.py
python -B ninth44.py --trap
python -B ninth44_physical.py
python -B ninth44_symbolic.py
~~~

See the [replay](ninth44-replay.txt). A [second integer
calculation](NINTH-44-CHECK.md) uses arbitrary precision, and
[the 28-variable reduction](NINTH-28-44.md) splits the 978 squares
into two branches. For the 594 using $h=0$ it determines the
nonzero linear term of the physical pivot.

[The lower-power obstruction](NINTH-44-OBSTRUCTION.md) specifies
where the same limiting equations cease to give a regular inverse.
The [eighth-power limit](EIGHTH-LIMIT-44.md) and [vanishing parameter
case](EIGHTH-ESCAPE-44.md) describe additional failures of that
particular choice of normalization.
