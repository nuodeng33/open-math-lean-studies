# Signed jumps give real single marks on both sides of the quadratic minimum

Use [LOG-CONE-44](LOG-CONE-44.md) for the same general real target $Y$, with all of
its rows fixed. Denote by $\mathcal C$ its smooth curve $f_1=f_2=0$,
$h\ne0$, oriented by the ordered equations $f_1,f_2$.
The limiting pencil of §6 of that note has a real marking at
**at least two distinct points for each sign of $h$**. At each
of those points the limiting marking has nonzero square in the
octic entry, is transverse in the curve parameter, and lifts
along the true weak surface with both signs of $\delta$.

Thus for each of the four sign choices of $h,\delta$ there
are at least two distinct ends of the real single-marking curve
of [MARKED-CURVE](MARKED-CURVE.md). The octic and quartic stay bounded on each end.
The ends at opposite signs of $\delta$ can have the same limiting
pencil and the same limiting marked position. The proof uses
universal leading forms and all the finite-quartic ends of
$\mathcal C$. The lower bound counts points of the curve. A true seven-product
inverse requires two distinct real positions at one and the same point.

## 1. Two successive real quadratics

Use $U=u-2d,\ D=v-2e$, $\eta=R_0/h,\ n=2\eta-c/2$,
$a_0=c-n$. Choose representatives
$$
 G=[S]_+-\mathrm{res}(S)\psi/h,\qquad F=WG .
$$
These are the limiting classes of LOG-CONE-44 §6. They are only
used as representatives of the pencil. They need not give the
full target after multiplication. Write, after dropping a scalar
multiple of $H$ from $G$,
$$
 \begin{split}
 G&=(T+nH+tL+xX^2+yX)H+B,\\
 B&=L(iX^2+jX)+(Di+Uj)X^3+e_0,\qquad e_0\in E .
 \end{split}                                                       \tag{1}
$$
First use $G-H^2(L+n)$ of degree at most 12 with slot 11
absent. Subtract $tHL$, the two lower multiples of $H$ and the
multiple of $H$ at degree eight. The remainder has degree at
most six since $\mathrm{res}(G/H)=0$. The coefficient at
$X^3$ in the second line is forced by $\mathrm{res}(WG/H)=0$.
In fact $\mathrm{res}(L^2 X^2/H)=-D$, $\mathrm{res}(L^2 X/H)=-U$
and $\mathrm{res}(LX^3/H)=1$. Dropping the multiple of $H$ did not
change either class, since $WH\in V$.

Write $p=(x,y)$, $q=(i,j)$, $k=(U,D)$, $q_3=Di+Uj$.
For the three constants $B_1,B_2,B_3$, use the coordinates
on $LX^2,LX,X^3$ modulo $V$ of
$$
 (L+n)B-iHX^2-jHX
       -\tfrac t2 L(xX^2+yX)-\tfrac{t^2}4 L^2.                     \tag{2}
$$
This has degree at most eight after cancellation, with slot
seven absent. Put $b=(B_1,B_2)$.

A position $\ell$ corresponds to $\lambda=\ell+a_0$, hence
$F+\ell G=(L+n+\lambda)G$. The first square coordinate
is $\lambda^2$. For $\lambda\ne0$ there is a real marking
exactly when there is a real $a$ satisfying
$$
 \begin{split}
 0&=b+ap/2-a^2 k/4+(\lambda+a/\lambda)q,\\
 0&=K(a,\lambda)=B_3+\lambda q_3+
             (xj+yi)/\lambda+2ij/\lambda^2-a^2 h/4 .              \tag{3}
 \end{split}
$$
To see this start with the product of
$T+nH+tL+xX^2+yX$ and $T+(n+\lambda)H$.
Modulo constants, all possible operands after the first three
square conditions are obtained by adding
$$
            A=(a-t)L/2+(iX^2+jX)/\lambda
$$
to the first operand and subtracting $A$ from the second.
Indeed the $H$ entries of the two operands are forced in some
order by the first coordinate. The $HX^2,HX$ corrections must
be $i,j$, forcing the two indicated entries of $A$.
The residual to the required polynomial is then
$(L+n+\lambda)B-(\lambda H-tL-xX^2-yX)A+A^2$.
Reducing by $V$ and using $L^2\equiv-U LX^2-D LX-hX^3$
gives (3). At $\lambda=0$ a marking would force $q=0$,
which is absent generically on this curve.

Assume $q\ne0$ and use
$$
 d_*(a)=\det(q,b+ap/2-a^2 k/4).
$$
At a real root there is a unique $\theta$ with
$b+ap/2-a^2 k/4=-\theta q$. The second quadratic is
$$
                         \lambda^2-\theta\lambda+a=0 .             \tag{4}
$$
When it has distinct real roots order them as
$\lambda_+>\lambda_-$. This leaves only the scalar $K$.

## 2. The index and all its possible jumps

At ordinary points use the integer
$$
 I=\sum_{d_*(a)=0}
 \mathrm{sgn}(d_*'(a))\,
 \frac{\mathrm{sgn}(K(a,\lambda_+))-\mathrm{sgn}(K(a,\lambda_-))}{2},
                                                                    \tag{5}
$$
where the sum is over simple real roots with two real simple
nonzero values in (4). Use (5) away from zero values of $K$.
On a general target it extends as a locally constant integer
except at transverse genuine markings solving (3), at which
it changes by one in absolute value.

Here are the precise genericity arguments. On the total curve
incidence with the data varying, the entries
$$
                   U,D,h,t,x,y,i,j,B_1,B_2,B_3
$$
are independent local coordinates among the parameters.
Indeed at fixed $d,e,c$ the first three are set by
$Y_{42},Y_{41},Y_{39}$. The two curve equations solve for
$Y_{31},Y_{27}$. Then $Y_{36},Y_{34},Y_{33}$ set $t,x,y$
successively, and $Y_{30},Y_{29}$ set $i,j$, by the leading
pivots of $S$. These changes may recalculate the two eliminated
rows. They do not affect any earlier pivot. Finally $Y_{28},
Y_{26},Y_{25}$ change the entries of $[S]_+$ at $4,2,1$
triangularly. Keep $\mathrm{res}(S)$ fixed by $Y_{23}$.
The row $Y_{28}$ does not enter $R_2$ by the missing first drop.
The projected multiplication by $L$ in (2) from these three
entries has determinant $-h$ up to the coordinate orientation.
These coordinates are thus unrestricted
on the open guards. Counting dimensions in this 44-dimensional
incidence, any two independent exceptional conditions are absent
over a general 43-dimensional target. All such counts may be
made over the complex numbers.

In particular $q=0$ is absent. The three coefficients of $d_*$
are independently variable through $k,p,b$ transverse to $q$.
At fixed coefficients the value of $\theta$ at a selected finite
root can be varied freely through $b$ parallel to $q$.
The last $K$ equation has free constant $B_3$. Consequently
the following are separate events, with simultaneous distinct
degeneracies excluded. More explicitly a vanishing leading
coefficient of $d_*$ leaves a simple linear polynomial with
nonzero constant. At a double root of $d_*$ the root is finite
and nonzero and the second discriminant is nonzero. At a zero
root of $d_*$ the other root is finite and nonzero and
$\theta(0)ij\ne0$. At a repeated root of (4) the first quadratic
has simple finite roots and the repeated value is nonzero.
All finite $K$ values at the exceptional events are nonzero.

* At a double $d_*$ root the two disappearing terms have
  opposite derivative signs and equal other signs. They cancel.
  At a double root in (4) the two $K$ signs agree and the
  contribution vanishes.
* As a simple $a$ passes zero the small $\lambda$ tends to zero
  and $K$ has the sign of $ij$ on both sides by its double pole.
  The ordering of the two roots does not switch.
* At a root escaping to infinity write $q=b'k$ at the limiting
  point, $b'\ne0$. We may assume $UD\ne0,\ 2UD\ne h,\ UD\ne2h$
  there by the same dimension bounds. The two roots have sizes
  $\lambda_{\rm large}\sim a^2/(4b')$ and
  $\lambda_{\rm small}\sim4b'/a$. Direct substitution in (3) gives
  $$
    K_{\rm large}/a^2\longrightarrow(2UD-h)/4,\qquad
    K_{\rm small}/a^2\longrightarrow(UD-2h)/8 .
  $$
  Their ordering is unchanged, as is the sign of the derivative
  at the escaping root, which tends to the negative of the
  nonzero linear coefficient of $d_*$. There is no jump.

At ordinary points the true zero condition is smooth by the
independent $B_3$. Generic smoothness applied to its projection
to the target gives only transverse isolated zeros on
$\mathcal C$, or none. Two such zeros cannot lie over the same
point of $\mathcal C$ generically. At distinct $a$ the two
$K$ equations have independent coefficients on $B_3,h$ unless
the two $a$ are opposite, itself an extra condition. At a fixed
$a$ the difference of $K$ values divided by $\lambda_+-\lambda_-$
is
$$
          q_3-(xj+yi)/a-2ij\,\theta/a^2 .
$$
This is an extra independent condition since $\theta$ is free
and $ij\ne0$ at a general true zero. We can also exclude
$\Phi=0$ there. Its free $Y_{19}$ does not enter any marking
equation. Similarly $a_0=0$ is an independent condition using
$Y_{35}$, with the other parameters recovered successively.
This proves the signed-jump assertion and excludes complications
at the lifting guards.

## 3. The unbounded quartic ends

Use the four ordered universal pairs $(m,C)$ isolated in
LOG-CONE-44 §2. For each sign of $h$, the indices at the
four ends are respectively
$$
                               0,\ 1,\ 0,\ 1 .                    \tag{6}
$$
Indeed the positive scaling by the parameter $t$ of that section
brings the data to the exact monomial $X^{44}$ and the parameters
to $d=-1,e=-\mathrm{sgn}(h)\sqrt{-m},c=C$. The equations (1)–(5)
are homogeneous for this dilation. In particular $a,\lambda$
have weights eight and four respectively in these equations,
and all signs in the test persist at a strict limiting value.
For $h>0$ the lists at the four ends, in any order of the $a$
roots, are as follows. Each entry gives the derivative sign,
followed by the signs of the two $K$ values when real.
$$
   (+;-,+),(-;-,+)\quad |\quad (-;\varnothing),(+;+,-)
             \quad|\quad\varnothing\quad|\quad
                   (-;-,+),(+;-,-).
$$
Reflection reverses the derivative sign and both $K$ signs,
preserving the index. The arithmetic in §6 checks both signs
directly.

## 4. All ends at bounded $d,e$

At each of the finite-quartic ends of LOG-CONE-44 §3 the index
equals **zero**. We include the calculation since cancellation
across an artificial cut at $h=0$ cannot just be assumed.
Write $r=\eta/c$, which tends to the unique real root of
$8r^3-8r^2+r+1=0$. Put
$$
 \begin{aligned}
 T_*&=(24r^2-8r+3)/8, &
 V_*&=(16r^3-8r^2+6r-5)/16,\\
 B_*&=(192r^4-128r^3+144r^2-240r+101)/256, &
 F_*&=(1536r^4-1024r^3+704r^2-576r+220)/256,\\
 t_*&=-2r,\quad v_*=(3-8r^2)/8,\qquad
 b_*&=(-8r^3+9r-4)/8 .
 \end{aligned}
$$
As $|c|\to\infty$ use the limiting finite $k,U,D$ in the limits
on the right below. The leading powers in (1) and (2) are
$$
 t/c^2\to T_*,\quad p/c^2\to T_* k,\quad
 q/c^3\to V_* k,\quad b/c^4\to B_* k,\quad B_3/c^4\to UD F_* .
$$
At the next order use **the current** $k$ in each determinant.
There is a common nonzero coefficient $\Delta$ with
$$
  \det(p,k)/c\to t_*\Delta,\quad
  \det(q,k)/c^2\to v_*\Delta,\quad
  \det(b,k)/c^3\to b_*\Delta .
$$
For verification use $H=[Z]_{>0}-rc\psi$ and
$$
       S=\sum_{\nu\ge0}\binom{-1/2}{\nu} c^\nu Z^2 L^{1-\nu}.
$$
For each power of $c$ keep the first eight slots, starting at
degree $20-4\nu$. The deepest relative drop needed for the transverse coefficients
is seven. The correction $-\mathrm{res}(S)\psi/h$ in $G$
is old, so may be omitted in recovering $p,q$. For (2) its only
effect is to add $\mathrm{res}(S)$ to $B_3$ by $L\psi\equiv-hX^3$.
The coefficient of $c^4$ here uses drop five.
The polynomial coefficient check in [log_h_zero.py](log_h_zero.py) gives
$$
 \Delta=-D^2 e+DU d^2+D Z_2-D Z_4 d+Dd^3-De^2
                   -U^2de-U Z_1+U Z_4 e-Ud^2e .
$$
At $h=R_0=0$ this equals
$D[Z/L]_{-2}-U[Z/L]_{-3}$ by division. In particular
$\det\partial(h,R_0)/\partial(d,e)=21\Delta/16$ since
$(h_d,h_e)=-7(D,U)/4$ and
$\nabla R_0=-3([Z/L]_{-3},[Z/L]_{-2})/4$.
Nonvanishing was already ensured in LOG-CONE-44.

Writing $a=c^2 A$, the limiting first quadratic, after division
by $c^6\Delta$, is
$$
   v_*(B_*+AT_*/2-A^2/4)-V_*(b_*+At_*/2).
$$
For $\lambda=c z$ the limiting equation (4) for $z$ has the
sum $-(B_*+AT_*/2-A^2/4)/V_*$ and product $A$.
The final expression divided by $UD c^4$ tends to
$$
                 F_*+2V_* z+2T_*V_*/z+2V_*^2/z^2 .
$$
At one simple $A$ root the second quadratic has negative
discriminant. At the other it has two distinct nonzero real
roots with both final expressions strictly positive. Hence
the index is zero for either sign of $c$ and of $UD$.

## 5. Oriented count and lifting

Consider separately each sign $\sigma$ of $h$. At an unbounded
quartic end the coordinate change in LOG-CONE-44 §2 has
sign $-\sigma$. The sign of the outgoing direction relative
to the orientation of $\mathcal C$ is thus $-\sigma$ times
the sign of the two-variable Jacobian in that section. These
Jacobian signs are $+,-,+,-$ in the order of (6).
The net jump of $I$ across the oriented curve is consequently
$$
                -\sigma\big(0-1+0-1\big)=2\sigma .
$$
All other ends have index zero by §4. Closed components have
zero net jump. This proves the lower bound of two distinct
real marking points for this sign of $h$. The count concerns
all components and uses no assumption about their pairing.

The first two quadratic roots are simple at these points, and
$\lambda\ne0$. Thus the first five coordinates of the real
square test, including the value of $\ell$, are solved with
invertible derivative. One can see this by successively solving
for the first three difference coordinates, then solving the
two projected rows in (3). Their Jacobian is a nonzero multiple
of $d_*'(a)(1-a/\lambda^2)$. The remaining coordinate is
transverse in the curve parameter by §2. Apply LOG-CONE-44 §6,
where the constant-shift ratio called $\lambda$ there is
$2\Phi/(h a_0)$ and is unrelated to the position coordinate
of this note. The limiting marked equations are regular in the
same variables, and the full weak families are analytic up to
the end in the pencil classes. The implicit function theorem
therefore retains this **real** marking for all sufficiently
small nonzero values of $1/s$ on both sides. By (10) of
LOG-CONE-44 these sides have opposite signs of $\delta$.
The positions remain finite with strictly positive first square.
These are ends of the actual marked curves since $G_8$ diverges,
and the limiting $(d,e,c)$ and sign of that divergence separate
the ends obtained in this way.

This proves the theorem for a fixed general complete target.
The [two-position analysis](LOG-PAIR-44.md) exploits an additional
position going to infinity. The same position need not split for
every choice of lower target entries.

## 6. Reproducibility

Run [log_cone.py](log_cone.py), [log_index.py](log_index.py) and
[log_h_zero.py](log_h_zero.py) with assertions
enabled. The first and third require SymPy and the second also
uses python-flint. The [run log](log-ends-replay.txt) records all three outputs.
The sign script bisects the universal simple shape roots in
rational intervals 250 times and uses 384-bit real balls for
the displayed recurrences and two real quadratic tests. It
checks signs by strict interval comparisons. The finite-quartic
coefficient script verifies identities of polynomials in independent
symbols. No program for any chosen degree-44 target is searched
in these calculations.
