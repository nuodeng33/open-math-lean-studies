# A regular exterior for every direction of the second and fifth drops at 32

Use [history A, J14 §2](../degree32/function-field-abc/J14/README.md)
and the power convention of [THIRD-DROP-32](THIRD-DROP-32.md). All conclusions use ordinary
real products. For any centered monic $Y$ of degree 32 put
$$
 A=Y_{30},\qquad \beta=Y_{29},\qquad \gamma=Y_{27}.
$$
Assume $\beta\ne0$ and define
$$
\begin{aligned}
 L&=\max\{|A|,|\gamma/\beta|\},\\
 R&=\max\left\{|\beta|^{2/3},
      \ \max_{2\le j\le13}|Y_{32-2j}|^{1/j},
      \ \max_{2\le j\le13}|Y_{29-2j}/\beta|^{1/j}\right\}.
\end{aligned}                                                       \tag{1}
$$

**Theorem.** There exists a universal finite $C>0$ such that
$L>C R$ suffices for a regular genuine six-product inverse in A.
The coefficients of $1,X,X^2,X^4$ are arbitrary. In particular at
fixed nonzero third drop and all other fixed entries, the whole
exterior of the $(A,\gamma)$ plane is attained regularly. This is
uniform for arbitrary families on which $R$ stays bounded, with
the coordinates of the plane measured as $(A,\gamma/\beta)$.
For ordinary $(A,\gamma)$ it is uniform on compact sets of frozen
data avoiding $\beta=0$. [MIXED-PLANES](MIXED-PLANES.md) gives an explicit constant for mere
inclusion at all three budgets. Here §6 additionally separates **two
affinely inequivalent third spaces** at every sufficiently distant
point. The stronger conclusion uses a potentially larger constant.

Consequently a possible open gap normalized by signed dilation to
$\beta=1$ is confined by
$$
 \max\{|Y_{30}|,|Y_{27}|\}
 \le C\max\left(1,\max_{2\le j\le13}
             \{|Y_{32-2j}|^{1/j}, |Y_{29-2j}|^{1/j}\}\right).
$$
This conclusion concerns the entire budget even if A is not the
only history being considered. At $\beta=0$ use the separate
closure theorem of THIRD-DROP. No global density at $\beta=1$
follows from this exterior.

## 1. A signed change of variables and a uniform transfer

Write $F$ for the A coefficient map on the 27 active entries, and
$G_\omega$ for its odd rescaling in THIRD-DROP. Set
$$
 d(w)=w/2\quad(w\text{ even}),\qquad
 d(w)=(w-3)/2\quad(w\text{ odd}).
$$
For any signed $r\ne0$, let $D_r$ multiply coordinates of weight
$w$ by $r^{d(w)}$. Let $B_b$ multiply the odd coordinates by $b$.
Use the indicated input or output lists for these operators. Then
$$
                   D_r F(D_r^{-1} B_\beta z)
                       =B_\beta G_{r^3\beta^2}(z).                   \tag{2}
$$
Indeed an output monomial of weight $w$ with $k$ odd factors has
sum of input exponents $d(w)-3\lfloor k/2\rfloor$. The equation holds
for either sign of $r$. In particular no real square root of $r$ is
required. The two triangular guards of §2 have weight five and are
linear in the odd variables. Each is multiplied by $\beta/r$
on restoring the inputs, and the half-difference coefficient $q$
is multiplied by $r^{-2}$.

The input proved below is a **compact set** of regular $G_0$ inverses
with both triangular guards nonzero, $q=1$ and active targets
$$
              U e_{30}+ e_{29}+V e_{27}.                           \tag{3}
$$
The pairs $(U,V)$ are bounded away from $(0,0)$ and their projective
directions exhaust $\mathbb{RP}^1$. The inverses are obtained on three
arcs. No continuous switching rule among the arcs is required.

By applying the ordinary implicit function theorem at each point of
this compact set to $G_\omega(z)-y$, and then taking a finite subcover
of the resulting target neighborhoods with smaller radii, there is
an $\eta>0$ uniform over the set. All target displacements and $|\omega|$
of maximum size at most $\eta$ give regular real inverses with the
same strict guard conditions and $q>0$. The identity (2) applies
regardless of the sign of $\omega$ encountered in this test.

Choose a pair in (3) with the projective direction of
$(A,\gamma/\beta)$. Use the unique nonzero signed $r$ with
$r(A,\gamma/\beta)=(U,V)$. If $B_*$ bounds $\max(|U|,|V|)$, then
$|r|\le B_*/L$. All remaining coordinates of $B_\beta^{-1}D_rY$
have modulus at most $(|r|R)^j$ with $j\ge2$ by (1), and
$|r^3\beta^2|\le (|r|R)^3$. Thus one may take, for example,
$C=2B_*\max(1,\eta^{-1/2})$. Apply the uniform inverse and (2).
The diagonal changes are invertible, giving regularity for $F$.
The four low readouts restore the complete centered monic chart,
and the usual leading scaling and translation restore exact-degree
targets in arbitrary coordinates. This proves regular inclusion given (3).

## 2. The actual A chart and the first variation

Use $Q=X^4$ and $E=\langle1,X,X^2,Q\rangle$. In the ordinary
polynomial chart write
$$
\begin{aligned}
 H&=X^8+hX^6+B X^5+\chi X^3,\\
 T&=X^{12}+dX^{10}+fX^9+gX^7+t_6X^6+t_5X^5+t_3X^3,\\
 g&=\chi+h(f-B)+B(d-h),\\
 P&=X^4+aX^2+bX,\qquad
 M=(T+\omega_0 H)P+\alpha T+\sum_{0\le i\le8,\ i\ne7} v_iX^i,\\
 N&=qT+jH+kQ+lX^2+mX,\\
 F&=M^2-N^2+r_{12}T+r_8 H\bmod E .
\end{aligned}                                                       \tag{4}
$$
Here $\omega_0$ is a chart variable, independent of the odd-rescaling
parameter $\omega$. The necessary guards for our readback are
$$
        D(K,L)=\chi-hL-BK+2KL,\qquad
        D(d-h,f-B)\ne0,\qquad D(a,b)\ne0 .                        \tag{5}
$$
No sign or nonvanishing of $B$ or $b$ is needed. For clarity,
the third gate constructs $H$ modulo $E$ from
$(Q+(h/2+1)X^2+(B/2+c)X)(Q+(h/2-1)X^2+(B/2-c)X)$
with $c=hB/4-\chi/2$.
For $L_0=Q+KX^2+LX$, the three residual entries at $6,5,3$
of $(p_4Q+p_2X^2+p_1X)L_0-p_4 H$ are
$$
       ((K-h)p_4+p_2,\ (L-B)p_4+p_1,\ -\chi p_4+Lp_2+Kp_1).
$$
Their matrix is invertible precisely under the corresponding
guard in (5). Therefore one product using $L_0$ can incorporate
any correction of degree at most 8 with no row 7, modulo the old
space. For $T$ the row 7 was arranged by the formula for $g$.
Apply this construction first to $T$, then to $M$, using the
other guard. The final product is $(M+N)(M-N)$. This justifies
readback including at $B=0$.

To work at $\omega=0$, use $Z=X^2$ and a formal odd variable
$\xi$ with $\xi^2=0$. A polynomial with even part $P_0(Z)$
and odd part $XP_1(Z)$ is represented by $P_0+\xi P_1$.
Use this rule on each register in (4). The active output is the
even value and first odd variation, with entries at
$1,Z,Z^2,\xi$ discarded. It is the map $G_0$. We require
$$
           Z^{16}+U Z^{15}+\xi(Z^{14}+V Z^{13})\bmod E.           \tag{6}
$$

## 3. An incidence in twelve variables

Set $q=1$. Freeze the third drop at one. Replace $N$ by
$N-r_{12}/2$ and put $\sigma=r_8-jr_{12}$. This gives
$M^2-(N-r_{12}/2)^2+\sigma H\bmod E$. Write
$$
     M=M_0+\xi R_0,\qquad N-r_{12}/2=D_0+\xi E_0.
$$
In the following coefficient lists, and in the checker, denote these
four polynomials in $Z$ by $M,R,D,E'$ respectively. In particular
$D$ now denotes the shifted difference. Use the twelve
coordinates
$$
          (h,B,d,j,x,f,g,y,a,\omega_0,\sigma,k).                   \tag{7}
$$
The quantities $x=t_6+jh$ and $y=t_5+jB$ are free. Recover
$$
\begin{gathered}
   \chi=g-dB+h(2B-f),\qquad b=\tfrac12-f,\qquad L_0=\omega_0-j,\\
   U=2(d+a),\qquad V=2(g+af+bd)+U/2,\\
 D=Z^6+dZ^5+jZ^4+xZ^3+kZ^2+D_1 Z+D_0,\qquad
 E'=f Z^4+g Z^3+y Z^2+E'_1 Z+E'_0 .
\end{gathered}                                                       \tag{8}
$$
The value of $U$ is row 30 and $b$ is fixed by row 29.
The value of $V$ comes from row 27, since $M_7=d+a$ and
$R_6=f+b=1/2$.

Here is a triangular elimination. In each assignment the coefficient
being solved for still has the temporary value zero in the right side.
Use ordinary subscripts for powers of $Z$.

1. Start with $M=Z^8$ and $D_1=D_0=0$. For $i=7,\ldots,0$
   descending, set
   $M_i=([D^2-M^2]_{i+8}+U\mathbf1_{i=7})/2$.
   The two temporary zeros in $D$ do not enter these rows.
   Put $\alpha=M_6-da-\omega_0$. Set successively
   $D_1=[M^2-D^2]_7/2$ and $D_0=[M^2-D^2]_6/2$.
2. Start with $R=0$, $E'_1=E'_0=0$. For $i=6,\ldots,0$
   descending, set
   $R_i=[DE'-MR]_{i+8}+(\mathbf1_{i=6}+V\mathbf1_{i=5})/2$.
   Set $E'_1=[MR-DE']_7$ and $E'_0=[MR-DE']_6$ successively.

The eleven remaining equations are
$$
\begin{aligned}
 M_5&=x+L_0 h+\omega_0 a+\alpha d,\\
 [M^2-D^2]_5&=0,\qquad
 [M^2-D^2]_4+\sigma=0,\qquad [M^2-D^2]_3+\sigma h=0,\\
 R_4&=y+L_0 B+a g+b\omega_0+\alpha f,\\
 R_3&=E'_1+L_0\chi+a(y+L_0B)+b(x+L_0h)+\alpha g,\\
 [MR-DE']_i&=0\quad(i=5,4,3),\\
 [MR-DE']_2+\sigma B/2&=0,\qquad
 [MR-DE']_1+\sigma\chi/2=0 .
\end{aligned}                                                       \tag{9}
$$
All omitted coordinates are recovered: $l=D_1$, $m=E'_0$,
$r_{12}=-2D_0$, $r_8=\sigma+jr_{12}$ and $t_3=E'_1-j\chi$.
The entries of $M$ and $R$ at the remaining low rows give the
eight freely adjustable coefficients $v_i$ by subtraction.
Thus (9) is equivalent to the indicated incidence in the original
chart. In particular the assignments used for the residuals were
all made with constant nonzero pivots. These same substitutions
and eliminations are valid on tangent vectors.

Write $P$ for the eleven left-minus-right residuals in (9).
At a point of $P=0$, if $DP$ has rank 11 and the one-form
$$
                          U\,dV-V\,dU                               \tag{10}
$$
does not vanish on its kernel, then the **whole** 27-coordinate
derivative of $G_0$ is invertible. To see this, let an input
variation give zero output. Subtract the corresponding multiple
of the infinitesimal $D_s$ dilation from (1) of [ANGULAR-DEGREE](ANGULAR-DEGREE.md),
so as to make its $q$ component zero. This is possible since
$q=1$ and its exponent is two. The output variation now
vanishes outside the two angular rows, where it is radial,
because the exponents of $U,\beta,V$ are $1,0,1$. By the
linearized triangular elimination this corrected input lies in
the tangent of (9). By (10) it is zero. The original variation
was therefore a multiple of dilation and must itself vanish
since $(U,V)\ne(0,0)$. This proves the rank assertion exactly
at the angular point, including each endpoint of a certified arc.

## 4. Three arcs covering the entire projective line

The [interval checker](a_angular_full.py) reads only
[the 65 rows](a-angular-seeds.txt). See [the replay](a-angular-replay.txt).
It proves existence of compact continuous arcs in (9). On all of
them both guards in (5) have magnitude greater than $1/1000$,
$DP$ has rank 11, (10) is nonzero on the kernel, and either
$U<-1/16$ or $V>1/16$. The strict endpoint bounds are as follows.

| Arc | Sign of first $U$ | Sign of last $U$ | First $V/U$ | Last $V/U$ |
| --- | --- | --- | ---: | ---: |
| 1 | $-$ | $+$ | $>933/1000$ | $<1002/1000$ |
| 2 | $-$ | $-$ | $>1040/1000$ | $<942/1000$ |
| 3 | $+$ | $+$ | $>953/1000$ | $<919/1000$ |

For a real slope $c$, use the continuous function $V-cU$.
On the first arc its endpoint signs differ whenever
$c\le933/1000$ or $c\ge1002/1000$, and $U$ itself changes sign.
On the second arc the signs of $V-cU$ differ for
$942/1000\le c\le1040/1000$, and the third covers
$919/1000\le c\le953/1000$. Thus every projective direction
is represented and no simultaneous zero of $U,V$ is used.
This proves the compact regular coverage needed in §1.

## 5. Exact verification on the whole arcs

Run with assertions enabled and python-flint 0.9.0.
~~~
python -B a_angular_full.py
python -B a_angular_direct.py
~~~

Every row begins with its arc number, then twelve position and
twelve normal entries in units of $10^{-14}$. The checker takes
dyadic midpoints with 224-bit Arb arithmetic. For each consecutive
pair $(x_0,v_0),(x_1,v_1)$ in the same arc, put $d=(1+t)/2$ and
append one equation to $P$:
$$
       J_t(z)=\big(P(z),\
              (1-d)v_0\cdot(z-x_0)+d v_1\cdot(z-x_1)\big)=0,
       \qquad -1\le t\le1 .                                        \tag{11}
$$
The intervals at the two ends impose exactly the respective
hyperplanes. Point Newton steps at 23 cosines supply polynomial
proposals $x(t)$ and $C(t)$ for the solution and a preconditioner.
The proof does not rely on correct interpolation or on the
accuracy of any floating predictor. The coefficients of these
two polynomials are fixed dyadic midpoints.

For the maximum-norm radius $r=2^{-37}$, the verified bounds are
$$
 \|C(t)J_t(x(t))\|_\infty<r/8,\qquad
 \sup_{\|z-x(t)\|_\infty\le r}
                  \|I-C(t)D J_t(z)\|_\infty\le l<1/8 .             \tag{12}
$$
Here the derivative is in $z$, matrix norms are maximum absolute
row sums and $l$ is the computed upper bound for the piece.
These are whole-interval tests. Each coefficient of a polynomial
in $t$ is enclosed by a real ball. A bound for the modulus on
$[-1,1]$ is the sum of the upper absolute values of all its
coefficients. The derivative test first adds independent input
balls of radius $r$ to the constant terms of $x(t)$. Each fixed
displacement in the box is covered on the entire interval, which
is sufficient for the stated supremum. The scalar computation
tape of (9) uses addition and multiplication only, with small
exact integer and dyadic constants. Its derivative is propagated
by ordinary product and sum rules.

Thus each $J_t$ has a unique solution in the box, at distance
at most $r/7$ from the proposal. The derivative is invertible,
so these solutions vary continuously and locally analytically.
At a shared endpoint the proposals from the two pieces are each
within $r/8$ of the same separate reference computed from the
single hyperplane row. The solution from either piece therefore
lies strictly inside the other box and uniqueness glues them.
For each outer endpoint the checker bounds the requested entries
within distance $r$ of that reference. This includes the solution.

For clarity, the last-column test in the code uses
$c=C(t)e_{12}$ and $J=D J_t(z)$, where $e_{12}$ is the last
standard vector of the twelve-dimensional equation list.
Then $J^{-1}e_{12}$ spans $\ker DP$ and
$$
 \|J^{-1}e_{12}-c\|_\infty\le\frac{l}{1-l}\|c\|_\infty .
$$
From (8) an upper bound for the norm of the one-form (10) is
$$
       |U|\big(4+2(|a-d|+|f|+|b|)\big)+4|V|,
$$
where $d$ here is the degree-ten entry of $T$. The checker
bounds the absolute value of (10) applied to $c$ from below
by more than the product of the last two bounds plus $2^{-20}$.
This proves (10) on the actual kernel. All these checks, including
the guards, are performed in the full boxes.

The three arcs use 41, 13 and 8 pieces. The seed discovery was
a continuation in the angular equations. It is described separately
in [A-ANGLE-SEARCH](A-ANGLE-SEARCH.md). None of the exploratory
continuations or their apparent endpoints are used in this proof.

## 6. Two genuine programs with affinely inequivalent third spaces

**Strengthening.** After increasing the universal $C$ of §1, every
target in (1) with $L>C R$ has two regular A inverses whose third
spaces cannot be identified by any real affine changes of input,
even when the changes are independent on the two programs.

For a centered octic as in (4), its third space is
$\langle1,X,X^2,X^4,H\rangle$. The ratio
$$
                            I=B^2/|h|^3
$$
is an affine invariant when $h\ne0$. Indeed first make the octic
monic and center it by its own seventh coefficient. The coefficients
at 6 and 5 are then well defined modulo the earlier space, and
their dilation weights are 2 and 3. For the inverse of §1,
the restored octic coefficients are $h/r,\beta B$. Hence
$$
                       I=\beta^2 |r|^3 B^2/|h|^3.                  \tag{13}
$$
The path test gives $|h|>1/2$ throughout. Thus $I\to0$
as $L/R\to\infty$, uniformly in direction, since $|\beta|^2\le R^3$
and $|r|=O(L^{-1})$.

We use three additional regular points. The
[reference checker](a_angle_compare.py) uses the routine of
[THIRD-DROP-32](THIRD-DROP-32.md) and the original proposals there and in [J15](../degree32/function-field-abc/J15/README.md).
The [replay](a-angle-compare-replay.txt) verifies the following.

* At each of $X^{32}\pm X^{30}$ the ordinary chart has a
  regular A inverse with $1/2<|B|<1$ and $1<|h|<3$.
* At $e_{27}+a_0e_{29}$ the first-variation chart $G_0$
  has a regular inverse with $|B|<3$, $|h|>3$ and $|a_0|>8$.

The checker applies five Newton proposals followed by an interval
test at radius $2^{-76}$. The maximum-norm displacement of the center
under the preconditioned iteration is below one quarter radius.
The derivative of the iteration has norm below $1/4$ on the whole
box. For the first variation it uses the replacement equation in
THIRD-DROP-32 and checks invertibility of the original derivative
as well. For the ordinary chart it uses the same interpolation at
$\tau=1$, restoring the actual row 29. All guards stay nonzero.

It suffices by compactness to consider any sequence with $L/R\to\infty$
and $(A,\gamma/\beta)/L$ convergent. If the limiting first coordinate
is nonzero, divide every ordinary row of weight $w$ by $|A|^{w/2}$.
The resulting active vector tends to the applicable one of the
two ordinary axes. Indeed $|\gamma|\le L|\beta|$ and $|\beta|\le R^{3/2}$,
and the remaining rows satisfy (1). The reference inverse persists
and has $I$ tending to a value above $1/108$. This proves the desired
inequivalence on this subsequence.

If the limiting first coordinate is zero then $\gamma\ne0$ eventually.
Pass to a convergent subsequence of the points of the compact arcs
used in §1. Their limiting pair has $U=0$. In this case the path
test also verifies $|V|>1/2$, $|h|<4$, and $|B|>1/4$.
By (13) the ratio
$$
                       \frac{I}{\beta^2|\beta/\gamma|^3}
$$
on the continued inverse tends to $B^2|V|^3/|h|^3>2^{-13}$.
For the second inverse take $r=\beta/(a_0\gamma)$ and replace the odd
multiplier $\beta$ in (2) by $\beta/a_0$. The normalized target then
tends to $e_{27}+a_0e_{29}$ and the new rescaling parameter tends to
zero. Hence the second inverse exists with the same ratio tending to
$$
                   B^2/(|a_0|^5 |h|^3)
                     <9/(8^5\cdot3^3)<2^{-16}.
$$
This again gives distinct third spaces. In both cases continuation can
be taken in a single inverse neighborhood at the limiting arc point.
A sequence of failures for arbitrarily large $L/R$ is therefore
impossible. In the second case the two absolute invariants can both
tend to zero, so the assertion is inequivalence of the actual spaces.

The ordinary exterior **without** separation also follows by just
the two reference constructions. Away from the vertical direction the
ordinary second-drop axis suffices, and towards the vertical direction
the reference first-variation inverse suffices. What the compact arcs
supply is a uniform family on the odd scale, and an additional
inequivalent inverse on the entire exterior.

## 7. Independent algebra check

[The symbolic check](a_angular_direct.py) reconstructs the unshifted
formula (4) over $\mathbb Q$ on the twelve independent variables.
It uses the $X$ coefficients directly, omitting products of two odd
coefficients. Read off $\alpha$ from row 28. Fit rows 26 down to 16
by even mean corrections, then fit rows 14 and 12 with $l,r_{12}$.
Fit odd rows 25 down to 17 by odd mean corrections. Take $t_3$
initially equal to $-j\chi$. Fit row 15 by varying $t_3$ while
holding the fitted mean fixed and then fit row 13 by $m$.
Only the corrections at 10, 9 and 7 are forbidden. Their values
agree identically with the first, fifth and sixth tape residuals.
The other eight residuals are exactly the five remaining active odd
rows divided by two and the three remaining active even rows, in
their indicated order within each parity. The check includes the
leading, centering, second, third and fifth drops. It uses no sampled
substitution for any of the twelve free variables.

This checks the equation reduction independently of the interval
calculation. The interval proof and the signed-scale argument are
still needed. There is no end-to-end Lean claim.
