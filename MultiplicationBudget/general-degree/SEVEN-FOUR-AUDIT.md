# Independent checks for the four high odd coefficients at degree 44

The two checkers take the path to the 86-record JSON Lines file as their
only argument. Use Python 3.10+ with python-flint and assertions enabled.

## Raw bounds and signed scales

Write $Y=P(X^2+c)+\gamma X Q(X^2+c)$ with $c=Y_{42}/22$ and
$\gamma=Y_{41}\ne0$. Let $(Q_{19},Q_{18},Q_{17})=(\Omega,q,r)$.
The three upper raw rows, after division by $\gamma$, are
$$
 \Omega+20c,\qquad q+19c\Omega+190c^2,\qquad
 r+18cq+171c^2\Omega+1140c^3 .
$$
For $i<17$ and $17\le h\le20$ the coefficient of $Q_h$ in the inverse
translation of the high raw terms is
$$
 \sum_{k=17}^{h}\binom hk c^{h-k}\binom ki(-c)^{k-i}
 =\binom hi(-c)^{h-i}(-1)^{h-17}\binom{h-i-1}{h-17}.
$$
This follows by taking the alternating partial sum of the binomial
coefficients. The checker expands the left side before taking absolute
values, then compares with this formula.

Use $N=1/8,\ D=1/4,\ C=191/100,\ C_0=1123/100,\ b=C/C_0,\ d=D/22$.
The two central bounds are
$$
 C^2+19db+190d^2=\frac{10080771071}{2717660000}<2^{7/3},
$$
$$
 C^3+18d C^2+171d^2 b+1140d^3
 =\frac{23076879285521}{2989426000000}<2^3.
$$
Thus with center normalized to $|\gamma|=1$, the previously omitted
rows 37 and 35 both fit the two-row test at radius $2^{1/3}$. Here
$D^3=N^2$ exactly. In the case $N|\gamma|\ge1$ with remaining radius
one, the retained row maximum is bounded above by
$1\le D|\gamma|^{2/3}$. This includes a tie, which the central and
boundary checks cover.

For $L=\max(\sqrt{|q|},\sqrt[3]{|r|})>0$ put
$(\alpha,\beta)=(q/L^2,\sigma r/L^3)$, $m=\sigma\Omega/L$.
When $\sqrt{|q|}=L$, choose $\sigma$ to be the sign of $\Omega$
with $+1$ at zero, yielding $(\pm1,u)$ and $m\ge0$. Otherwise
$\sqrt[3]{|r|}=L$ and taking the sign of $r$ gives $(u,1)$ and
allows both signs of $m$. At a tie either applicable rule suffices.
Setting $T=\sigma t/L$ gives the three signed slots $mt,\alpha t^2,
\beta t^3$ also for $t<0$. The remaining target slots use $T$ to the
indicated powers, with $\tau=\gamma^2T^3,\ \rho=-c\gamma^2T^4$.

## Verification and scope

[seven_four_check.py](seven_four_check.py) checks integer containment,
pairwise disjoint interiors and exact total area separately on the three
parameter rectangles. The finite union is closed, so any point it missed
would give an omitted relative neighborhood of positive area. This
includes all seams and endpoints.

At 212 bits, using the separate even and odd equations and reverse tape
of [seven_independent44.py](seven_independent44.py), the verifier checks
the fixed-point bounds in 38 external and 36 error directions. It also
checks positive splitting parameter, nonzero gate guard and a signed
scale interval satisfying $0<|t|<h$ throughout each box. There is no
need to choose a continuous inverse across boxes.

[seven_four_physical.py](seven_four_physical.py) uses the original
variable in 688 rational substitutions. It takes every rectangle
corner for both signs of $\gamma$, sets $|t|=h$ using the proposed
sign, and puts all retained raw terms on their individual bounds.
After computing the translation by direct polynomial composition,
it checks the feedback bounds and all 36 residuals of
[seven_cone.py](seven_cone.py) against the actual seven products.
These substitutions check the identities separately from the uniform
interval proof.
