# A plane cubic for real factorizations modulo the four-product space

This describes the fiber used in
[PARALLEL-REPAIR](PARALLEL-REPAIR.md). It concerns products of two
elements of $U=\langle H,L,X^2,X\rangle$ modulo $V=\langle1,U,HL\rangle$.
It does not assert that a given degree-24 pencil splits.
Use the constants $(u,v,h)$ of that note, with $h\ne0$. Let
$$
                         K=(p,A,B,x,y,z)
$$
be arbitrary in the six coordinates $H^2, HX^2,HX,LX^2,LX,X^3$.

## 1. A formula with two real square roots

Normalize the two operands for $\mu(M,N)=K$ as
$$
              M=(1,a,b,c),\qquad N=(p,d,A-pb,B-pc).
$$
The first three entries of the product are automatically correct.
For $p\ne0$ this normalization loses no product up to reciprocal
scaling. Put
$$
 \sigma=d+pa,\quad \delta=ad,\quad \gamma=d-pa,\quad
                          X_0=x+u\delta,\quad Y_0=y+v\delta .
$$
At $\gamma\ne0$ the next two entries require
$b=(X_0-aA)/\gamma$, $c=(Y_0-aB)/\gamma$. The last entry requires
$z+h\delta=bB+cA-2pbc$. On clearing $\gamma^2$ this becomes
$$
 \begin{split}
 E(\sigma,\delta)={}&(z+h\delta)(\sigma^2-4p\delta)
       -\sigma(X_0 B+Y_0 A)\\
        &+2pX_0Y_0+2\delta AB=0.                                 \tag{1}
 \end{split}
$$
In particular every solution of (1) with
$\sigma^2-4p\delta>0$ gives actual real factors. For $p\ne0$
use $\gamma=\pm\sqrt{\sigma^2-4p\delta}$,
$d=(\sigma+\gamma)/2,\ a=(\sigma-\gamma)/(2p)$.
The signs exchange the two factors up to reciprocal scaling.
For $p=0,\ \sigma\ne0$ take $d=\gamma=\sigma,\ a=\delta/d$.

Here is a choice that always works, including $p=0$.
Take $\sigma$ sufficiently large and positive. After division by
$\sigma^2$ the equation in $\delta$ has degree at most two and
tends coefficientwise to $z+h\delta=0$. The bounded root exists
by the implicit function theorem. Explicitly, if the divided
coefficients in descending degree are $a_2,a_1,a_0$, take
$$
   \delta=\frac{-2a_0}{a_1+\operatorname{sgn}(h)
                             \sqrt{a_1^2-4a_0a_2}} .
$$
The denominator tends to $2h$. Take the positive $\gamma$ and
use $a=\delta/d$ in all cases. Doubling $\sigma$ from 1 until
both radicands are strictly positive and the required denominators
nonzero always terminates. This is a direct construction using
only rational operations, signs and real square roots.

## 2. The general fiber

For generic $K$ and $p\ne0$, no real or complex factorization
is lost by the guard $\gamma\ne0$. Indeed $\gamma=0$ would give
a common root $a$ of
$$
                 upa^2-Aa+x=0,\qquad vpa^2-Ba+y=0 ,
$$
which is a proper exceptional condition. The generic assertion
uses general structure constants as well. Even on the exceptional
set the large-$\sigma$ construction in §1 works. We do not count
guard failures as valid factorizations by testing (1) alone.

The curve (1) is quadratic in each variable. With $\delta$ as
base, the discriminant in $\sigma$ is
$$
     D(\delta)=(X_0 B+Y_0 A)^2
      -4(z+h\delta)\big(-4p\delta(z+h\delta)
                           +2pX_0Y_0+2\delta AB\big).
$$
The cubic coefficient is $8ph(2h-uv)$. For
$(p,u,v,h,x,y,z,A,B)=(1,1,1,1,2,3,4,2,-1)$ the discriminant is
$8\delta^3+73\delta^2+120\delta-176$ with discriminant
$19769600$. Thus generically the curve is birational to the
smooth cubic $w^2=D(\delta)$ via
$w=2(z+h\delta)\sigma-X_0 B-Y_0 A$. A vertical component at
$z+h\delta=0$ is absent generically since $X_0B+Y_0 A$ is
generically nonzero there. The smooth projective model has
genus one: the double cover of the $\delta$-line has three
simple finite branch points and one at infinity, so
$2g-2=2(-2)+4=0$. In particular the unordered decompositions
modulo scaling have a genuine curve as their generic parameter
space. The real factor test on its affine part still needs the
sign $\sigma^2-4p\delta>0$.

## 3. Both product positions on a fixed pencil

There is also a direct use of (1) without fixing an initial
marking. For a pencil let its square vector be
$$
                        C(t)=C_0+tK_1+t^2q(W)
$$
as in [PARALLEL-REPAIR §3](PARALLEL-REPAIR.md). Two real finite
positions $m\pm r$, $r>0$, with real factors are equivalent to
$$
 \begin{aligned}
     \mu(A_*,B_*)&=K_1/2+m q(W),\\
     C(m)&=q(A_*)+r^2(q(B_*)-q(W)).                               \tag{2}
 \end{aligned}
$$
Indeed the two differences of the input pairs are
$Z_\pm=A_*\pm rB_*$. Adding and subtracting the two square
equations gives (2), and conversely. At each $m$ the first
equation has a real solution by §1. Whenever its first
coordinate is nonzero and the guard in §2 holds, use (1) for
this right hand side and write $A_*=sM,B_*=N/s$. The full
remaining equation becomes
$$
             C(m)=\alpha q(M)+\beta q(N)-\alpha\beta q(W),
                    \qquad \alpha,\beta>0 .                       \tag{3}
$$
Here $\alpha=s^2,\ \beta=r^2/s^2$, and every positive pair
recovers real $s,r$. This describes the entire generic matching
condition by a family of real cubics and positive parameters.
Surjectivity of the first line of (2) alone places no guarantee
on the second. The direct test (2) also covers the omitted
normalizations.

[Exact polynomial identities](polar_cubic.py) and
[local replay](parallel-repair-replay.txt).
