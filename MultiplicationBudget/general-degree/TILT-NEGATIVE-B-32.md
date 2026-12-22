# A stable rectangle for negative b and a constant square shift

Use the conventions of [TILT-AXIS-32](TILT-AXIS-32.md), now with
$$
  A=B=w=x=y=z=0,\qquad b<0,\quad c>0,\quad 0\le D/c^2<2/9 .
$$
This includes the whole closed range through $1/7$.
The scaled nilpotent target is $S^2$ where
$$
   S=l^4+Dt^4+U^3(3l^2/2+bt l+ct^2),\qquad U^4=0 .
$$
There is a nonzero-degree real A solution with both true product
guards nonzero. Thus an open neighborhood in the normalized target
and table parameters is covered, with no genericity exclusion.

## 1. The rectangle

Use the negative g branch and solve rows 1 and 3 of (9) of
[NEGATIVE-A-32](NEGATIVE-A-32.md) for $C=f^3,G=fd_g$.
Use $H,r,\nu,\mu,P_W=WV_g$ from TILT-AXIS-32.
For $v=-t>0$ put $p=|b|v,\ q=cv^2$.
With $\rho=Dv^4$, rows four and two after elimination read
$$
 \mathcal B=B_0+B_1p+B_2q,\qquad
 \mathcal L=L_0+L_1p+L_2q+\rho(n_0+n_1p+n_2q).
$$
Here $n=n_0+n_1p+n_2q$. All coefficients depend only on j.
The verification below gives $B_1,B_2<0$ throughout $0<j\le7/50$.
$B_0$ is positive up to its unique positive zero
$j_*\in(.133,.134)$. Therefore for $0<j<j_*$ the equation
$\mathcal B=0$ has one positive simple root $v(j)$, tending to
zero at $j_*$.

It suffices to stop earlier at $j_1=13/100$. At this section
$L_0+L_1p+L_2q$ and n are both positive at the two intercepts of
$\mathcal B=0$ in the nonnegative quadrant. They are affine in
$p,q$, so $\mathcal L(j_1,v(j_1))>0$.

On the other hand, as $j\downarrow0$,
$$
 \frac{\mathcal B}j\to3/16-q/4,\qquad
 \mathcal L\to (8Dv^4-1)\frac{3|b|v}{16}
$$
uniformly on compact v intervals. Consequently $v(j)\to\sqrt{3/(4c)}$.
At this limit $8Dv^4=9D/(2c^2)<1$. Hence $\mathcal L(j_0,v(j_0))<0$
for some sufficiently small fixed $j_0>0$.

Choose a compact rectangle over $j_0\le j\le j_1$ with its two
vertical sides at positive v values strictly below and above the
range of $v(j)$. Its boundary image under $(\mathcal B,\mathcal L)$
crosses the negative vertical ray exactly once and transversely.
The degree has absolute value one.

## 2. Guard check on the whole segment

For $0<j\le j_1$ the segment $\mathcal B=0$, $p,q\ge0$, has
$C>0,\ P_W>0$. Moreover write
$$
 T=3/2+12G,\qquad L_{\rm gate}=-jT-2C-p/2 .
$$
On the segment both quadratic forms
$$
 D_1=2P_WT+nL_{\rm gate},\qquad
 D_2=2P_WT+2nL_{\rm gate}+n^2
$$
are strictly negative. These are the two product guards times
$2P_W$. At a common zero of the residuals, $nP_*=2\mu P_W\ne0$
because $\mu>0$ on the negative branch. The same six pivots as
in TILT-AXIS-32, now with $\mathcal B_v<0$, apply around an
isolated sign-changing zero on the arc. The residual is analytic
and has opposite endpoint signs. Solving the six pivot equations
near a short subarc preserves the sign change and both guards
under small normalized perturbations. The negative-t conversion in
NEGATIVE-A-32 §7 applies since $Dt^4$ is unchanged. The recovery
therefore yields genuine six-product programs.

## 3. Exact verification

The [script](tilt_negative_b32.py) reuses the bivariate reduction in
[square_signed32_check.py](square_signed32_check.py). It clears the row
1,3 determinant to $\mathcal K=H^8 K<0$. Write
$\widehat B_i=\mathcal K H^5 B_i$. The common multiplier is positive.
Two homogeneous representatives for the segment endpoints are
$$
       X=(\widehat B_1,-\widehat B_0,0),\qquad
       Y=(\widehat B_2,0,-\widehat B_0)
$$
in coordinates $(1,p,q)$. Both first entries are negative.
Evaluate the numerators for $C,P_W,\mathcal L|_{\rho=0},n$ at these points
with respective denominators
$\mathcal K,\mathcal K H^4,\mathcal K H^4,\mathcal K H^3$,
also dividing by the first coordinate. For each guard form
the coefficients on $X,Y$ and the mixed coefficient
$D_i(X+Y)-D_i(X)-D_i(Y)$ are negative after the positive denominator
clearings $\mathcal K^2H^4,\mathcal K^2H^6$. Homogeneity then certifies
the entire segment.

The script checks K and $B_0$ by subresultants, and excludes zeros
of each remaining interval test by taking its resultant with the
branch quartic after removing factors of $\mathcal K H j$.
For these remaining tests, at every positive resultant root in the
specified range the linear
subresultant has coefficients of opposite signs by rational interval
arithmetic. Hence each such candidate has $g>0$. The signs at
$j=13/100$ are computed by reducing modulo the specialized quartic
and checking the isolating interval for its negative root.
For the affine residual and n only that endpoint is needed.
Run `python -B tilt_negative_b32.py` beside the two existing
dependencies with SymPy and python-flint. See the
[replay](tilt-negative-b32-replay.txt).
