# Signed error propagation and a larger real seven-product region

Use the real centered monic problem, notation and seven products of
[SEVEN-CONE-44](SEVEN-CONE-44.md). In particular put
$$
 \gamma=Y_{41},\quad \Delta=Y_{39}-\tfrac{10}{11}Y_{42}\gamma,\quad
 S=\{3\}\cup\{5,\ldots,40\}\setminus\{39\},\qquad
 R=\max_{j\in S\cup\{42\}} |Y_j|^{1/(44-j)}.
$$

**Theorem.** For $\gamma\ne0$, either inequality
$$
           2|\gamma|\ge R^3,\qquad
           |\Delta|\ge \tfrac1{10}\sqrt{|\gamma| R^7}                 \tag{1}
$$
suffices for exact real evaluation in seven nonscalar products.
The first test permits every value of $Y_{39}$. The separate
translated cone test improves to
$$
                        M_*\le 11.23\,|\Omega| .                      \tag{2}
$$
The simple volume bound below gives exact coverage above **97.66 percent**.
[Conditional integration](SEVEN-VOLUME.md) raises this to
**98.2722 percent**. The [three-row test](SEVEN-THREE.md) also
permits row 37 to vary arbitrarily under a different upper-row condition.
The four free entries are unrestricted. For $\gamma=0$ the same
closure conclusion as in SEVEN-CONE-44 follows by limits.

Three changes are used together. First keep each product error with
its signed coefficients through the final matrix multiplication.
Second, change the basis of the external box by a fixed translation
inside each rectangle. Third, let the scale vary independently,
checking two signs only at its endpoints. The intermediate values
of the free coefficient $a$ can even have the wrong sign for an
actual inverse. The fixed point itself has $a>0$ in this test.

## Coefficient bounds

Use $c=Y_{42}/22$, $\Omega=\Delta/\gamma$, and
$Y=P(X^2+c)+\gamma XQ(X^2+c)$. Here $P_{22}=Q_{20}=1$, $P_{21}=0$.
The quantity $M_*$ is the maximum of $|P_i|^{1/(22-i)}$ for
$3\le i\le20$, $|Q_i|^{1/(20-i)}$ for $1\le i\le18$,
$|\gamma|^{2/3}$ and $|c\gamma^2|^{1/4}$.
Let $m_{2i}=22-i$ and $m_{2i+1}=20-i$ for rows in $S$.
The [rational checks](adjoint_bounds.py) use the shifted bounds
$B_j(D,A,b)$ proved in SEVEN-CONE-44, with the arguments bounding
$R^2,R^3/|\gamma|,|\Omega|$ respectively. Write $C=11.23$.

* Normalize $|\gamma|=1$ by dilation. For $R^3\le2$ take
  $(D,A,b)=(1.59,2,0.23)$. Then $D^3>A^2$ and
  $B_j(D,A,b)<(Cb)^{m_j}$ in all 36 rows, with analogous bounds
  for $1,D/22$ at weights 3 and 4. Thus (2) covers $|\Omega|\ge b$
  by monotonicity of the ratios in $b$.
* For $2|\gamma|<R^3$, normalize $R=1$. With $t=\sqrt{|\gamma|}$
  and $K=1/10$, it suffices to check
  $t^{m_j}B_j(1,t^{-2},K/t)<(CK)^{m_j}$,
  $t^7<(CK)^3$ and $t^8/22<(CK)^4$ at $t=0.708$.
  The left sides have nonnegative powers and coefficients in $t$,
  and $0.708>1/\sqrt2$. This gives (2) for $|\Omega|\ge K/t$.

The unit cube estimate follows by the same integration over
$Y_{39},Y_{41}$ as before. The uncovered fraction is bounded by
$$
                 \frac{2K}{3A^{3/2}}\,\frac{812}{820}<0.0234 .
$$

## The scale and the translated coordinates

It remains to prove (2) and to cover
$|\gamma|=1,\ R^3\le2,\ |\Omega|\le b$. In both cases write $f$
for the 36 residuals in [seven_cone.py](seven_cone.py) with
37 inputs $x$ and 38 external entries. In box 0 use exactly the
first convention of SEVEN-CONE-44, $a=1$, $x_5=\xi$.
Set $\eta=0.031$. Its external box has center zero and radii
$\eta^{m_j},\eta^3,\eta^4$. The new check proves
$0<\xi<\eta/C$. With $T=\xi/\Omega$ the physical external
parameters are therefore in the box under (2), for either sign
of $\Omega$. The same Brouwer argument applies.

For boxes 1 through 10 set $d=Y_{42}$ in the following target
formulas only. The $d$ used inside the gate equations remains
$-4h/3$. Partition $(d,Y_{40}/D^2)$ by the ten closed rectangles
in the list RANGES in [adjoint_bounds.py](adjoint_bounds.py).
The first four entries are endpoints multiplied by 100.
The last two entries are positive scale endpoints $s_0,s_1$
multiplied by $10^5$. The script checks coverage of
$[-D,D]\times[-1,1]$ cell by cell.

At any $s\in[s_0,s_1]$ require
$$
 T=s^2,\quad Z=s^2(X^2+c),\quad U=\gamma sX,\quad
 U^2=Z+\rho,\quad \rho=-ds^2/22,\quad \xi=\Omega s^5 .
$$
The desired output is $s^{44}Y(X)$. In the slot basis its row 41
is $s^3$. The map $f$ uses the second convention of SEVEN-CONE-44
with $x_5=a$ free. We will impose $x_5=s^3$ at the fixed point.

Here is the exact external coordinate change. Put
$b_j=s^{44-j}Y_j$ on even rows of $S$ and
$b_j=\gamma s^{44-j}Y_j$ on odd ones. In the even and odd
polynomials in $Z$ the target below the top rows is obtained
by expanding
$$
 \begin{aligned}
 (Z+\rho)^{22}-22\rho(Z+\rho)^{21}
       &+\sum_{i=3}^{20} b_{2i}(Z+\rho)^i,\\
 s^3(Z+\rho)^{20}+(\xi-20s^3\rho)(Z+\rho)^{19}
       &+\sum_{i=1}^{18} b_{2i+1}(Z+\rho)^i .
 \end{aligned}
$$
The odd polynomial multiplies $U$. The omitted entries belong to
the free readout.

Take $r$ to be the midpoint of the whole interval for $\rho$ in
this rectangle and let $\delta=\rho-r$. The external coordinates
$\omega$ begin with $\rho,\xi$. To obtain the other 36 coordinates,
subtract $Z^{22}$ and $s^3 Z^{20}$ respectively from the two
polynomials, translate $Z$ to $Z-r$, and take the coefficients
in $S$. Add $462r\rho$ to coordinate 40. These are fixed **linear**
coordinates on the required external list. Undoing the last
addition and translating back gives the matrix $F_r$ implemented
by the function transform. Thus the input to $f$ is $F_r\omega$.

For clarity the following formulas justify all external boxes.
For row $j=2i$ or $2i+1$ put $n=22$ or $20$ respectively,
$k=n-i$, and
$$
 D_{ni}=\binom ni\big((1-k)\delta^k-kr\delta^{k-1}-(-r)^k\big).
$$
Before adding $462r\rho$ the even coordinate is
$$
 \sum_{l=i}^{20}\binom li b_{2l}\delta^{l-i}+D_{22,i}.
$$
After the addition row 40 simplifies to
$b_{40}-231\delta^2+231r^2$. The odd coordinate is
$$
 \sum_{l=i}^{18}\binom li b_{2l+1}\delta^{l-i}
                 +s^3 D_{20,i}+\binom{19}i\xi\delta^{19-i}.
$$
The function window bounds these expressions by
$|\delta|\le\max|\rho-r|$ and
$|b_{2l}|\le(Ds_1^2)^{22-l}$,
$|b_{2l+1}|\le A s_1^3(Ds_1^2)^{20-l}$.
For row 40 it uses the specified signed interval for
$Y_{40}/D^2$ and $0\le\delta^2\le\max|\rho-r|^2$.
For the endpoint tests the same bounds are recomputed at the
single endpoint while **keeping $r$ fixed**.

## The fixed point

For each certificate take its specified external center $p$ and
radii $e$, with $F_r=I$ in box 0. The integer proposals give
$x_0,V_0$ and the positive error radii $r_i$ in units of
$10^{-15},10^{-10},10^{-14}$ respectively. At $(x_0,F_r p)$
let $J,D'$ be the two blocks of the derivative of $f$. Put
$$
 B_0=\operatorname{mid}((JV_0)^{-1}),\quad
 L_0=-\operatorname{mid}(V_0 B_0 D' F_r),\quad
 x=x_0+V_0z+L_0(\omega-p).
$$
The [script](adjoint_check.py) checks invertibility of $B_0$,
positive $\kappa$, nonzero prefix guard and
$$
 |(z-B_0 f(x,F_r\omega))_i|<r_i
 \quad\text{for all}\quad |z_i|\le r_i,\quad |\omega_j-p_j|\le e_j .
$$
For boxes 1 through 10 use the actual $\omega(s)$ above. The
script proves $x_5>s_0^3$ at $s_0$ and $x_5<s_1^3$ at $s_1$
throughout the error box. Consequently the continuous map
$$
 (z,s)\longmapsto
 \left(z-B_0 f(x,F_r\omega(s)),
      \operatorname{clip}_{[s_0,s_1]}(s+x_5-s^3)\right)
$$
preserves the closed product of the error box and scale interval.
A Brouwer fixed point has $s$ interior, hence $x_5=s^3$ and
$f=0$. The original seven products now give the target exactly.

## Signed remainder calculation

For the 74 independent normalized variables $v$ use
$$
 y=c_y+a_y v+v^\mathsf{T}Q_yv+\sum_j k_{yj}\epsilon_j .
$$
The matrices are symmetric. Each nonconstant scalar product in
the common-subexpression graph introduces one new symbol
$$
 \epsilon_j=(x-c_x)(y-c_y)-(a_xv)(a_yv).
$$
For that product the quadratic part is
$c_xQ_y+c_yQ_x+\operatorname{sym}(a_x^\mathsf{T}a_y)$.
Its signed error row is $c_x k_y+c_y k_x$ plus the unit row for
the new symbol. Addition and multiplication by constants are linear
on these rows. If $A_x=\sum|a_{xi}|$ and
$H_x=\sum|Q_{xil}|+\sum_{m<j}|k_{xm}|b_m$, likewise for $y$,
then $b_j=A_xH_y+A_yH_x+H_xH_y$ bounds $|\epsilon_j|$.
This follows by expanding the two increments. In the final test
the error contribution is $\sum_j |(B_0 k)_{ij}|b_j$, preserving
all signed cancellations before that absolute value. The other
terms use the same coefficient sums after subtraction of $z$.

Run **python -B adjoint_check.py** with python-flint and assertions
enabled. It uses [these seeds](adjoint-seeds.json), the original
seven_cone.py and seven_bounds.py, and 152-bit balls.
The [replay](adjoint-replay.txt) lists every bound. An independent
[translation test](adjoint_substitution.py) checks 90 rational
substitutions including endpoints, with [replay](adjoint-substitution-replay.txt).
[A second implementation](seven_middle44.py) verifies the cone test
and all ten central rectangles, including the endpoint signs.
See the [interval replay](seven-independent-replay.txt) and the
[additional checks](SEVEN-THREE.md).
The conditions leave open the density question on the remaining region.
