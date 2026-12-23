# An explicit ordinary coefficient radius at the eighth powers

Use the six-product charts and the closed squares of
[PURE-CENTER-32](PURE-CENTER-32.md). Let
$$
 Q=X^4+aX^2+bX+c,\qquad
 \rho=\max(|a|^{1/2},|b|^{1/3},|c|^{1/4})>0,\qquad
 E=\langle1,X,X^2,X^4\rangle .
$$
The same integer certificate gives the following quantitative
conclusion. Every centered monic $Y$ of degree 32 satisfying
$$
       \boxed{|[X^i]\big(Y-Q^8\big)|\le 2^{-256}\rho^{32-i}
              \quad(i=3,5,6,\ldots,30)}                          \tag{1}
$$
has a regular exact B program. The four coefficients in $E$ are
unrestricted. The fairly small numerical radius in (1) is a
sufficient bound. The proof does not assert optimality.

## 1. The available margin

Use the units and majorants of the arbitrary-precision
[verifier](pure_check.py), now expressed in real units.
Write $W=2^{128}$. At each certified square let $P$ be the
predictor, $r$ the final real radii and $F$ the original active
residual. The fixed-point test with preconditioner $R$ has the
form
$$
        R_*(b_*+N(r))+L_* r\le q r.                               \tag{2}
$$
Here $R_*,b_*,L_*$ bound $R,F(P),I-RF'(P)$ entrywise. The
vector $N(r)$ bounds all terms of error degree at least two in
$F(P+u)$ on $|u|\le r$, using the three-term positive arithmetic
of [QFACE-CERTIFICATE](QFACE-CERTIFICATE.md). All bounds are
absolute coefficient sums, so they apply also on the complex
polydisk. We use the following verified margins:
$$
       q\le1-10^{-9},\qquad |h|,|v|\ge10^{-9},\qquad
       r_i\ge2^{-74},\qquad N_i(r)\ge 1/W .                       \tag{3}
$$
The first two follow from the maximum ratios and minimum guard
magnitudes in the [integer transcript](pure-check32-replay.txt).
For the third, each accepted radius has undergone at least one
enlargement by the additive term $\lfloor W/10^{22}\rfloor/W$.

For the fourth bound set all predictor magnitudes to zero,
all error radii to one grid unit except the fixed entry five,
and the three shape coefficients to zero. Keep all literal
constants including the coefficient one on $Z$ in $U^4$.
Evaluate the same positive arithmetic, with its upward rounding.
Every active row still has at least one unit in the degree-at-least-two
component. This is a single integer test in
[pure_physical.py](pure_physical.py). Monotonicity proves the bound
for every accepted square and its actual radii. In particular this
lower bound is on the **computed majorant**. The actual nonlinear
terms are allowed to cancel.

## 2. Simultaneous perturbations in the slot basis

Fix a table on a certified square. Keep the two upper slots
$D_2=D_3=0$. One may change $D_5$ and **all 24 remaining active
slots** by arbitrary amounts of magnitude at most
$\epsilon=2^{-184}$ at once.

Indeed a perturbation of the 24 targets adds at most
$W\epsilon R_*N(r)$ to the absolute bound on the fixed-point
map by (3). The entire dependence on $D_5$ in the prefix is
$$
 H_3=5hv/2+D_5/3,\qquad T_7=-hv/2+D_5/3 .
$$
The fourth pivot is $10hv+D_5/3$ and stays nonzero by (3).
The old absolute bound on the quadratic contribution of each
of these two entries already includes $r_h r_v/2$. Each added
constant is therefore bounded by
$$
                  \ell=\epsilon/(r_h r_v)\le2^{-36}
$$
times the old quadratic contribution.

To check the effect on the product expression, expand the same
sum of products as in the positive arithmetic, before combining
signed terms. Every term has at most three occurrences of $H,T$
combined, as is immediate from the two final B products. Allow
the looser bound four. In the difference between the perturbed
and original expressions choose any nonempty subset of occurrences
where an added constant is taken. Replace each such constant in
the bound by $\ell$ times the old absolute quadratic contribution
at that occurrence. The resulting product belongs to the
degree-at-least-two part counted in $N(r)$. Given any nominal
term the sum of these factors over all eligible nonempty subsets
is at most $(1+\ell)^4-1$. Positive slot reductions and upward
rounding in $N(r)$ preserve the bound. Thus the entire additional
contribution is bounded by
$$
            \left(W\epsilon+(1+\ell)^4-1\right) R_*N(r).
$$
Combining with (2) gives a new ratio at most
$q(1+2^{-56}+2^{-33})<1$. This bounds the **whole** change of
the fixed-point map on the same box. No bound on a separately
perturbed derivative is needed for the strict-inclusion argument
of the main proof. Consequently the perturbed equations have a
regular inverse with valid product guards.

## 3. Ordinary to slot coordinates

Replace $Y$ by $\rho^{-32}Y(\rho X)$ and $Q$ by
$\rho^{-4}Q(\rho X)$. This reduces to $\rho=1$.
Remove a free readout so that $Y=Q^8+V$ with $\deg V\le30$
and every coefficient of $V$ of magnitude at most $\eta=2^{-256}$.
To match the two top slots use
$$
                    \widehat Q=Q+(V_{30}X^2+V_{29}X)/8 .
$$
Then $\deg(Y-\widehat Q^8)\le28$. The scale of $\widehat Q$ is
at least $8/9$ since one of the original coefficients $a,b,c$
had magnitude one.

Choose a certified square for $\widehat Q$. With the scale $s_0$
of that square, $s_0\in\{1,2\}$, write
$U=\tau X$, $Z=\tau^4\widehat Q$, where
$|\tau|=s_0/\rho(\widehat Q)\le9/4$. In the reduced slot basis
the absolute coefficient sum of $U^j$ is at most $3^j$. Indeed
the three shape coefficients have magnitudes at most $4,8,16$,
and the reduction of four powers has weighted cost at most
$$
                      1+4\cdot3^2+8\cdot3+16<3^4 .
$$
Powers of $Z$ cost one. Thus the contribution of
$\tau^{32} V(U/\tau)$ has absolute sum at most
$$
         \eta\sum_{j=0}^{30}|\tau|^{32-j}3^j
          \le (9/4)3^{32}\eta
$$
by the geometric sum starting at the second drop. Write
$\tau^4 Q(U/\tau)=Z+L$. Before reduction the absolute sum of
$L$ at $U$-weight three is at most
$(9|\tau|^2+3|\tau|^3)\eta/8\le162\eta/8$.
The remaining contribution from $(Z+L)^8-Z^8$ has reduced
absolute sum at most $(1+162\eta/8)^8-1$.
Together these estimates give less than $2^{-184}$.
By construction $D_2=D_3=0$ and slot 31 vanishes. Section 2 now
applies, proving (1). At each target, the matched quartic and
the scale may be held fixed when performing local inversion.

The [physical transcript](pure-physical32-replay.txt) includes
the scalar checks from `python -B pure_physical.py 32`. See the
[section bound](PURE-SECTION-32.md) for the behavior of raw
weights on this domain as $\rho$ tends to zero.
