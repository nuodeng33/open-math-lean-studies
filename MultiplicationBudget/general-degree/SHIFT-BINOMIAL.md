# A binomial family with a free cubic coefficient

The two cases below are independent. Work in
$\mathbb R[Z,U]/(U^4)$ with slots $[4i+j]=[Z^iU^j]$ for $0\le j<4$.
Use the six-product B chart or the seven-product real split chart
of [QUARTIC-POWERS-67](QUARTIC-POWERS-67.md) as specified in
[NIL-GRADES-CHECK](NIL-GRADES-CHECK.md). The four entries
$1,Z,U,U^2$ are free.

| products | $n$ | $k$ | $s$ | $d=k-2$ | $c$ |
|---|---:|---:|---:|---:|---:|
| 6 | 32 | 8 | 3 | 6 | $2925/7$ |
| 7 | 44 | 11 | 4 | 9 | $18278/7$ |

For $1\le j<d$ define
$$
       u_j=s\,\frac{\binom n{n-5-4j}}{\binom n{n-5}},
                   \qquad c=u_1 .
$$

**Result.** Every real $\lambda$ has a regular inverse in the indicated
chart at
$$
 Z^k+U^3\left(s Z^d+\sum_{1\le j<d}u_j Z^{d-j}+\lambda\right).
                                                                    \tag{1}
$$
The inverse uses all 24 or 36 residual rows with the three
upper slots fixed, with nonzero fourth-product determinant and
positive splitting parameter at seven. The stronger statement is
that for $D\ne0$ the family
$$
 Z^k+U^3\left(D Z^d+\frac{D}{s}\sum_{1\le j<d}u_j a^j Z^{d-j}
                       +\lambda\right)                            \tag{2}
$$
has such inverses for every real $(a,\lambda)\ne(0,0)$. The omitted
pair has no such regular inverse in these particular coordinates.
No conclusion about arbitrary real programs at the omitted pair
is needed.

## 1. Reduction to three closed intervals

Make the invertible substitution
$$
   Z=N Z',\quad U=bU',\quad b^3=sN^2/D,
$$
and divide the output by $N^k$. Both scalars are real and nonzero.
Choose the absolute value of $N$ to be
$$
 |N|=\max\left(c|a|,\ \big|s\lambda/D\big|^{1/d}\right)
$$
and its sign to agree with a for $a\ne0$, positive otherwise.
The new leading entry is $s$, and the remaining parameters become
$a'=a/N,\ \lambda'=s\lambda/(D N^d)$. Thus $0\le ca'\le1$,
$|\lambda'|\le1$, with equality in at least one upper bound.
The compact tests, with $0\le t\le1$, are

| mode | slot $n-5-4j$, $1\le j<d$ | slot 3 |
|---:|---|---|
| 0 | $u_j/c^j$ | $2t-1$ |
| $-1$ | $(u_j/c^j)t^j$ | $-1$ |
| $+1$ | $(u_j/c^j)t^j$ | $+1$ |

All other residual slots are zero. In (1) the middle interval
uses the fixed scale $N=c$ for $|\lambda|\le c^d$. The two
outer intervals use $N=|\lambda|^{1/d}$ and $t=c/N$.
They include the limiting endpoints at $t=0$.

Here is why the scaling preserves regularity. Write $h=x_0,v=x_4$
and use the first five coordinates in the order of QUARTIC-POWERS-67.
Under the substitution, divide the octic H by $N^2$ and the twelve
T by $N^3$. The five new variables are the old ones multiplied by
$$
       (b^2/N,\ b^2/N^2,\ b/N^2,\ b^3/N^3,\ b/N).
$$
The $U^3$ entries of H and T in the old chart have the same added
constant $D/s$, and it is multiplied by $b^3/N^2$. The guard
$D/s+\gamma hv$, with $\gamma=10$ or $77/9$, has this same
multiplier. In every subsequent linear combination the multiplier
on a coefficient is the scale of its register divided by the scale
of the new form. The four old scales for $Z,U^2,U,1$ are
$N,b^2,b,1$. At six the scales for $M,K,N_{\rm form},F$ of the
end gates are $N^3,N^2,N^3,N^5$, and $x_{24}$ is divided by $N^6$.
At seven the two forms of leading order twelve have scale $N^3$,
the other two have scale $N^2$, and the two last factors have
scales $N^6,N^5$. The new splitting parameter is $x_{21}/N^2>0$.
A sign reversal can exchange the two signed products.

All variable multipliers and all row multipliers
$N^{i-k}b^j$ are nonzero. The resulting derivatives are related by
invertible diagonal changes. This proves that it suffices to
certify the three compact tests at each budget.

## 2. Two integer proofs of regularity

The [six-product records](shift-binomial32.txt) and
[seven-product records](shift-binomial44.txt) have 14 intervals
each. A line starts with the mode, $l,w$ and then the 25 or 37
integers proposing the chart center in units of $2^{-48}$.
Entry $x_5=0$ is unused. The interval is $[l,l+w]/2^{18}$.

Both calculations use Taylor degree eight. This includes every
coefficient in the target curve exactly before rounding, since
$d-1$ is five or eight. On one closed interval set
$$
              t=(2l+w+w v)/2^{19},\qquad |v|\le1 .
$$
The target is independent of the inverse variables, so its
enclosure is subtracted only from the residual and the predictor
equations. All derivative and nonlinear remainder estimates remain
the ones of NIL-GRADES-CHECK. In particular the proof re-evaluates
the complete residual at the proposed predictor.

* [The first check](shift_binomial.py) uses arbitrary-precision
  integers in units of $2^{-128}$. It uses
  $\binom n{5+4j}$, expands the affine powers over the rationals,
  rounds each coefficient down and charges one unit per inexact
  coefficient. It verifies consecutive endpoints from 0 to 1 and
  uses the two center refinements of [nil_grades.py](nil_grades.py).
* [The second check](shift_binomial_check.py) builds the target by
  polynomial multiplication over the rationals using
  $\binom n{n-5-4j}$. It tests containment, pairwise disjoint
  interiors and exact total length in each mode. It starts from
  the stored centers directly. A temporary translation unit uses
  the existing C++ fixed-point verifier with its target loader
  extended to nine coefficients of the first variable. Coefficients
  round down to $2^{-96}$ units, with nine units charged on every
  row. The original guard, truncation, overflow and integer-product
  checks apply, with signed-overflow and undefined-behavior traps.

The residual bound, linear defect and higher-order majorant give
strict componentwise inclusion on a real box and its complex
polydisk. The argument of [QFACE-CERTIFICATE](QFACE-CERTIFICATE.md)
gives a real zero and an invertible derivative there. The first
check bounds the magnitude of $1+10hv$ from below at six and
both $|9+77hv|$ and $x_{21}$ from below at seven. The second
checks the same strict guards.

| degree | cells in modes $-1,0,+1$ | largest inclusion ratio bound, first | second |
|---|---|---:|---:|
| 32 | $4,6,4$ | $999913224/10^9$ | $993788820/10^9$ |
| 44 | $4,6,4$ | $990836123/10^9$ | $994108481/10^9$ |

[The scaling check](shift_binomial_scale.py) forms $(1+X)^n$
as a polynomial and checks every coefficient enclosure in both
implementations. It also expands the residual map with all chart
variables indeterminate and the unused symbol at index 5 reserved
for $D/s$. Each monomial has two integer weights for $N,b$.
Testing the coefficient multiplier with $N=2,b=3$ verifies both
weights exactly by unique factorization. This tests 548 monomials
in 24 rows at six and 5811 monomials in 36 rows at seven.

## 3. Scope and the omitted point

The compact union has a uniform open neighborhood of regular
solvability in the normalized residual variables and in nearby
multiplication tables, by the implicit function theorem and
compactness. The upper slots can also vary by the prefix recovery
of [QUARTIC-DENSITY-67](QUARTIC-DENSITY-67.md). For physical
tables one must still check that the transformed target and the
table enter that neighborhood, and that the chosen physical
basis is invertible. No uniform estimate of the inverse in
unscaled ordinary coordinates is used.

At $a=\lambda=0$ the positive scalings with $b=N^{2/3}$ fix
the target and preserve $D$. At seven they send the positive
$x_{21}$ to $x_{21}/N^2$, giving a nonzero kernel direction at
any solution. At six every free variable has a nonzero weight
under this one-parameter action. For the first five these weights
are $1/3,-2/3,-4/3,-1,-1/3$, and for the later readouts the
scale of each old register is strictly below that of the form.
A nonsingular solution would therefore require every variable
zero. At zero the five derivatives in the $N_{\rm form}$ block
vanish, since the end expression is
$K(M^2-N_{\rm form}^2)+F(M+N_{\rm form})+x_{24}K$ and both
$N_{\rm form},F$ vanish. This proves the claimed exception
inside the specified charts.

## Replay

Use Python 3.10 or newer with assertions and python-flint.
The second proof also needs Clang with signed 256-bit integers.

~~~text
python -B shift_binomial.py 32
python -B shift_binomial.py 44
python -B shift_binomial_check.py 32
python -B shift_binomial_check.py 44
python -B shift_binomial_scale.py
~~~

See the integer runs at [32](shift-binomial32-replay.txt) and
[44](shift-binomial44-replay.txt), the C++ runs at
[32](shift-binomial32-check-replay.txt) and
[44](shift-binomial44-check-replay.txt), and the
[coefficient and scaling replay](shift-binomial-scale-replay.txt).
