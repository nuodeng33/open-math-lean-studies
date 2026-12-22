# A second integer proof and weighted neighborhoods at seven

## Independent verification

[The Python verifier](ninth44_check.py) reads the 978 proposed
square centers of [NINTH-44](NINTH-44.md). It uses the
arbitrary-precision integer series and inclusion criterion of
[quartic_power_check.py](quartic_power_check.py). It requires
Python 3.10 or newer with python-flint and assertions enabled.
It uses no C++ code. For example, run

~~~text
python -B ninth44_check.py --jobs 8
~~~

The number of workers affects scheduling only. See the
[replay](ninth44-check-replay.txt).

There are four changes from the fixed-width verification.

1. Terms are collected in $Z$ before descending reduction of
   $U^6,U^5,U^4$. The table in this check has $\mu=0$. It
   preserves $Z$ degree. For the three divided rows and slot
   40 only degrees at least eight of $T^2G,G^2$ matter. As $G$
   has $Z$ degree five, $T^2$ can discard degrees below three
   when forming these rows. The ordinary product $FG$ is formed
   in full.
2. The derivative propagates automatically. Every scalar carries
   a sparse list of its partial derivatives. The code forms
   $G=tV_1+(1-t)V_2+E_G$ and differentiates the entire expression
   for the three residuals, including the term $[40]\big(T^2G\big)G^2$.
3. The grid for computations has unit $2^{-128}$. A matrix inverse
   at 220-bit precision proposes an integer preconditioner, then
   the degree-eight predictor is recomputed with error bounds
   using only integer arithmetic. Cancellation between equal
   monomials is used up through degree nine in the corrected
   linear term, as in
   [QFACE-CERTIFICATE](QFACE-CERTIFICATE.md).
4. The checks on $m,v$ and either $h$ or $J_*$ use the new
   predictor and radii. For a series $X_i$ with total absolute
   bound $u_i$ and radius $r_i$ in the same units, the comparison
   is $2|[0]X_i|>u_i+r_i$. For the polynomial $J_*$ the perturbation
   allowance is the sum of its linear and higher error bounds.

## A direct consequence for varying lower coefficients

The proof of [NINTH-44](NINTH-44.md) also gives weighted open
regions. Keep $Q,D$ fixed and use the coefficients $c_{ij}$ of
its §4. For $Q\ne X^4$ let $s=|\eta|^{1/9}$. For sufficiently
small $s>0$, it suffices that
$$
                 |c_{ij}|\le c_*s^{a_{ij}}
$$
in every nonfree slot $n=4i+j$ other than 3. Use a sufficiently
small common positive $c_*$ and the following exponents.

| slot $n$ | $a_{ij}$ |
|---|---:|
| $42,41,39$ | $13-i$ |
| $40,38,37,35,34,31$ | $11-i$ |
| other active slots | $9-i$ |

Indeed $|\lambda|\asymp s$ for the finitely many values of $z$
in the proof. In a putative failing sequence let $s,c_*$ tend
to zero together. The divided rows and upper parameters converge
to their limiting values. The additional two powers on slots
$42,41,39,34,31$ imply (10) there. The same implicit neighborhoods
therefore apply.

For $Q=X^4$ take $s=|\eta|^{1/33}$. The sufficient exponents are
$44-n$ on $42,41,40,39,38,37,35$ and $36-n$ on other active slots.
The limiting denominator is already nonzero.

In particular $Q^8$ may have coefficient of order
$|\eta|^{1/9}$ in the first case or $|\eta|^{4/33}$ in the second,
with sufficiently small implied constant. This allows simultaneous
motion of all lower pure coefficients at their indicated scales.
No claim is made for an additional fixed nonzero $Q^8$ coefficient.
