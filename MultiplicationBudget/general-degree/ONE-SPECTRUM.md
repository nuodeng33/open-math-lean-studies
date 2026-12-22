# One exact position and every real HX-correction count at degree 44

Take a centered monic real target
$$
 Y=X^{44}+\sum_{i=0}^{42}Y_iX^i,\qquad M=\max(1,\max_i |Y_i|).
$$
Use the coordinates of [ONE-DIRECTION](ONE-DIRECTION.md),
$$
 S=X^2,\quad Q=X^4,\quad L=Q+dS+e_0X,\quad T=HL,\quad
 V=\langle T,H,Q,S,X,1\rangle,
$$
where $H$ is monic of degree eight with $H_7=H_0=0$. Set
$$
 u=H_6-2d,\quad v=H_5-2e_0,\quad
 h=H_3-H_6e_0-H_5d+2de_0,\quad j=uv-2h.
$$

**Theorem.** For every such $Y$, every real $d$ with
$|d|\ge 2^{207} M$, every $k=1,\ldots,9$, and either prescribed
sign of $h$, there are real data
$$
 \begin{aligned}
 A_0&=(T+U_1)(T+U_2),\qquad U_i\in\langle H,Q,S,X\rangle,\\
 G&=H^2(L+c_0)+HC+D_0,\qquad \deg C,\deg D_0\le6,\\
 F&=A_0+\beta G+F_0,\qquad Y=FG+E,\qquad F_0,E\in V
 \end{aligned}
$$
with $uvhj\ne0$, regular in the 43 variables at fixed $d$.
Exactly $k$ real positions $\lambda$ allow
$A_0+\lambda G+\tau HX$ to be a product of two real elements of
$V$ modulo $V$ for some real $\tau$. There are nine distinct
positions over $\mathbb C$, all finite. Among these nine,
$\lambda=0$ is the only position allowing $\tau=0$, even over
$\mathbb C$. The data may be taken real analytic along each tail
of $d$.

Thus every admissible count with one exact direction is realized
on both tails, for each target. The second exact direction needed
for a seven-product program remains a separate condition. Compare
[the zero-mark families](WEAK-WALL.md) and [the two-mark programs](POSITION-COUNTS.md).

## The finite and infinite positions

By [PENCIL-44, §1 and §3](PENCIL-44.md), $V^2/V$ has basis
$$
 T^2,\quad T\mathcal U,\quad\mathcal B,\qquad
 \mathcal U=(H,L,S,X),\quad
 \mathcal B=(H^2,HS,HX,LS,LX,X^3).
$$
Here $V^2$ denotes the span of products. The $\mathcal B$
coordinates of a square in $\mathcal U$ are
$$
 q(r,s,x,y)=(r^2,2rx,2ry,2sx-us^2,2sy-vs^2,2xy-hs^2).
$$
The coordinate change from $(H,Q,S,X)$ to $\mathcal U$ sends
$(r,s,x,y)$ to $(r,s,x-ds,y-e_0s)$. In these new coordinates
write $\delta=U_1-U_2$ and $\sigma=U_1+U_2$. Project $G$ modulo
$V$ to $TR+n$, with $R$ in $\mathcal U$ and $n$ in $\mathcal B$.
Its leading term forces $R_1=1$ in one-based indexing.
The projection matrix uses columns
$(T,H,Q,S,X,1,T^2,T\mathcal U,\mathcal B)$ and rows
$0,\ldots,6,8,\ldots,14,16,20,24$.
These rows determine elements of $V^2$ by its direct sum
$\mathbb R[X]_{\le6}+H\mathbb R[X]_{\le6}+H^2\langle1,L,L^2\rangle$.
For $m(z,w)=q(z+w)-q(z)-q(w)$, a corrected position at infinity
would express $n$ modulo $HX$ in the image of $m(\cdot,R)$.
Indeed a product of degree 20 must have input degrees 12 and 8,
and the $T\mathcal U$ coefficient fixes the second input up to a
constant after normalizing the first. The script excludes this
possibility by testing the determinant of the four image vectors
and $n$ after deleting the third coordinate.

At a finite position, both inputs must have degree 12. Normalize
them to be monic and delete their constants modulo $V$. Their
sum after subtracting $2T$ is $\sigma+\lambda R$. Thus their
difference must solve
$$
 q(r,s,x,y)=(p,a,b-4\tau,c,d_1,e_1),\qquad
 (p,a,b,c,d_1,e_1)=q(\delta)+\lambda(m(\sigma,R)-4n)+\lambda^2 q(R).
$$
The sum and difference recover the two inputs, so this condition
is also sufficient.

For $pa\ne0$ put $t=s/r$. The fourth and fifth equations, using
the last to recover $b-4\tau=2p(e_1+hpt^2)/a$, yield
$$
 P=up t^2-at+c=0,\qquad
 J=2hp^2t^3-avpt^2+2pe_1t-ad_1=0.
$$
Define
$$
 A=a^2j+2pu(ch-ue_1),\qquad B=a(d_1u^2-cj),\qquad
 \mathcal D=(upB^2+aAB+cA^2)/u^2 .
$$
The identity
$$
 u^2J+At+B=(2hput-aj)P
$$
gives $At+B=0$, hence $\mathcal D=0$. Necessity extends to
$pa=0$ by the polynomial identity on the image of $q$ after
substitution, since the equation omits the third coordinate.
The same identity gives zero constant and degree-ten
coefficients in $\lambda$ by applying it to $q(\delta)$ and
$q(R)$ and using homogeneity. The script evaluates the expanded
polynomial $\mathcal D$.

At roots with $paA\ne0$, take $t=-B/A$, $r^2=p$, $s=rt$,
$x=a/(2r)$ and $y=(b-4\tau)/(2r)$. These formulas solve all
equations with
$$
 4aA^2\tau=W=(ab-2pe_1)A^2-2hp^2B^2.
$$
At a real root, real inputs exist exactly when $p>0$.

## Interval proof at the monomial

Run `python -B onespectrum.py` with python-flint and assertions
enabled. The [script](onespectrum.py) uses the [integer seeds](one-spectrum-seeds.json)
and gives the [replay](one-spectrum-replay.txt). Each row stores
$k$, the sign of $d$, the number of real roots of $\mathcal D$
and 44 integers in the order of ONE-DIRECTION with $d$ appended.
After division by $10^{15}$ take dyadic midpoints at 650 bits.
Hold the last coordinate $d_*$ fixed. Eight Newton steps only
propose a dyadic center $z_*$ for rows 0 through 42 of $Y$,
denoted by $\Psi$.

On the entire box of radius $\rho=2^{-180}$ around $z_*$,
in maximum norm, the script proves for one fixed matrix $B_*$ per box
$$
 \|I-B_*D\Psi\|_\infty<1/4,\quad
 \|B_*\|_\infty<2^{24},\quad
 \|B_*\Psi(z_*)\|_\infty<2^{-380}.
$$
Since $2^{-380}+2^{24}2^{-206}+\rho/4<\rho$, contraction gives
a regular inverse for every target in the closed coefficient
box of radius $2^{-206}$ about $X^{44}$.

In each parameter box the script verifies degree nine and
uses complex root approximations only to propose nine disjoint
disks of radius $\epsilon=2^{-62}$. For each center $w$ it tests,
writing $\mathcal D(w+z)=\sum c_i z^i$,
$$
 |c_0|+\sum_{i=2}^9 |c_i|\epsilon^i < |c_1|\epsilon .
$$
By Rouché's theorem each disk contains one simple root. Disks
centered on the real line contain a real root by conjugation,
and all other disks miss the real line. The enclosing squares
exclude $paA=0$ throughout. The sign of $p$ is checked on every
real disk. All disks except the one containing zero exclude
$W=0$. The position at zero is exact by construction.

An [independent check](onespectrum_check.py) forms the products
directly and uses finite differences exact through degree four
in each input separately. It recovers the square entries by projection
at $-1,0,1$. It uses Sylvester determinants against $p,a,A,W/\lambda$
and Sturm–Tarski counts with weights $1,p$. The [second replay](one-spectrum-check-replay.txt)
verifies all 18 rows by this method.

## Restoring the target

The certificates have $0<|d_*|<2$. Choose the entry with the
desired $k$ and sign of $d$. For $s=\sqrt{d_*/d}>0$, the lower
coefficients of $s^{44}Y(X/s)$ have norm at most
$Ms^2\le2^{-206}$. Solve there and undo scaling by replacing
each polynomial of assigned degree $m$ with $s^{-m}P(sX)$,
using degrees $4,8,12,20,24,44$ for $L,H,T,G,F,Y$. This gives
$d=d_*/s^2$, sends $h$ to $h/s^5$, and sends a position and
its correction to $(\lambda/s^4,\tau/s^{15})$. Regularity at
fixed $d$ survives the invertible linear changes, giving analytic
branches by the implicit function theorem and uniqueness inside
each box. If the opposite sign of $h$ is wanted, solve instead
for $Y(-X)$ and reflect the result back. This preserves $d$
and the positions, negating $h$ and the corrections.
