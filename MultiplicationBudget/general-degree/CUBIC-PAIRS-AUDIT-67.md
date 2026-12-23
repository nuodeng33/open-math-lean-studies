# Uniform quantifiers for the cubic-pair slices

This checks §§1–3 of [CUBIC-PAIRS-67](CUBIC-PAIRS-67.md) and
sharpens the exponents using the additional low-coordinate
estimate in [ORDINARY-356](ORDINARY-356.md).
Use the same centered monic targets, notation and direction boxes
as in the cubic-pair argument. Write
$$
 L=3k-7,\quad d=k-2,\qquad
 (\omega,\alpha)=
 \begin{cases}
 (0,1/(k-1)) & Q\ne X^4,\\
 (3/(n-7),4/(n-7)) & Q=X^4 .
 \end{cases}
$$

**Bounds.** In each of the following three rows the fraction of
exceptional bases is $O(r^\nu)$ as $r\downarrow0$. In the
whole-line statements a base is exceptional if **some** real
$\lambda$ gives a failure of regular exact evaluation. A single
exceptional set of bases suffices for all $\lambda$.

| free cubic entries | unrestricted addition | $\nu$ |
|---|---|---|
| $p_0,p_h,p_l$, $1\le h<l\le d$ | none | $\omega+(h+l)/L$ |
| $p_0,p_h,p_d$, $1\le h<d$ | $\lambda X^3$ | $\omega+h/L$ |
| $p_0,p_h,p_l,p_d$, $1\le h<l<d$ | $\lambda X^3$ | $\omega+\alpha(h+l)/d$ |

The noncubic coordinates remain free in all cases. In the last
two rows $p_d$ can also be fixed since the varying coefficient
absorbs it exactly. The estimates are for full-dimensional
boxes or balls in the indicated subspaces. In particular the
exponent $(h+l)/L$ in the first row has no truncation by a
second exponent at either budget.

## 1. Uniform coordinates and low-coordinate widths

Fix the original quartic $Q$. Write $a=|p_0|$, and use $q$ for
the **total** coefficient on the constant cubic slot after the
base contribution is included. Thus $q=rp_d$ with no unrestricted
addition and $q=\lambda+rp_d$ otherwise. This is the cubic
remainder modulo the original $Q$. Discard $E$ throughout.

The matched quartic $\widehat Q$ that removes the three top
coefficients satisfies $\widehat Q=Q+O(r)$ independently of q.
Indeed $\deg X^3=3$ and the matched coefficients are at degrees
$n-2,n-3,n-4$. The leading variation of $\widehat Q^k$ lies in
$Q^{k-1}\Pi_2$ and has no cubic component. Changing the basis for
the bounded part of $rP$ affects coordinates by $O(r^2)$.
The term $q X^3$ remains **exactly** $q X^3$ under the basis
change. Thus the cubic entries become $rp_i+O(r^2)$ for $i<d$
and $q+O(r^2)$ for the last. All other active entries are $O(r)$,
with none at quartic index $k-1$. The constants are uniform on
bounded boxes independently of the magnitude of $q$.

For $Q=X^4$, (2) of ORDINARY-356 implies on every failure
$$
 |P_5|\lesssim r^{2/(n-7)},\quad
 |P_6|\lesssim r^{1/(n-7)},\quad |q|\lesssim r^{1+\alpha}.
                                                                    \tag{1}
$$
The first two are ordinary coefficients independent of every
selected cubic entry. Thus all ensuing bounds on base widths in
the cubic entries gain the common factor $r^\omega$ by integration
in these two entries.

For $Q\ne X^4$, [the cubic remainder test](QUARTIC-POWERS-67.md)
excludes failures in $Cr^{1+\alpha}\le |q|\le c_0$ for a sufficiently
large fixed $C$ and small fixed $c_0>0$. Indeed the distance modulo
$E$ is $O(r+|q|)$, and the power on $|q|$ is $1/(1+\alpha)$.
In particular, for fixed base only, $l=d$ forces $|p_d|\lesssim
r^\alpha$ on any failure, for either quartic type. The unbounded
range of $q$ will be handled separately when necessary.

## 2. Widths from the pair criterion

Outside $a<C_0r$ with a sufficiently large fixed $C_0$, the scale
in CUBIC-PAIRS-67 satisfies $|\theta|\asymp(ra)^{1/3}$.
The discarded part costs $O(r^{1+\omega})$ by (1) when applicable.
Use the maximum $N$ in that paper, including the adjusted last
entry even if it is unbounded. With $f=\theta N^{-2/3}$ and
$Z=\widehat Q/N$, one has
$$
  (fX)^4=f^4 NZ-\hat a f^2(fX)^2-\hat b f^3(fX)-\hat c f^4 .
$$
The pure terms scale by $N^{i-k}$ and the other two layers
by $N^{i-k}/f$ and $N^{i-k}/f^2$. The cubic entries scale by
$N^{-j}$ after division by $\theta^3$ at position $d-j$.
Thus the pair test is uniform over any magnitudes of two retained
entries. Throughout this section assume all other normalized cubic
slots are below the strict threshold apart from the $O(r^2)$ errors
just discussed. In the first and second rows of the table this
uses exactly the two allowed entries. In the third row we will
verify the extra condition below.

If $0<N\le1$, $a^2 N^L\ge C_1 r$ makes all required errors small.
The cubed second-layer bound is $O(r/(a^2N^L))$ and the first is
$O(r^2/(aN^{L+2}))$, which is smaller up to constants by the
factor $ra/N^2$. The pure bound is $O(rN^{2-k})$.
For the table, $|f|^3=O(ra/N^2)$, and the cubic residual errors
are $O(r/(aN^d))$. Substituting $r\le a^2 N^L/C_1$ checks every
bound for $C_1$ large since $a$ is bounded. Hence a failure in
this regime, including $N=0$, forces
$$
        |p_i|\lesssim r+r^{i/L}a^{1-2i/L}                          \tag{2}
$$
for each of the two retained base entries. For an unrestricted
last entry use only $i=h$ in the second row of the table.
Because $2d<L$, each width is $O(r^{i/L})$ on the bounded box.

If $N\ge1$, the largest powers of $N$ in the first and second
layers are $-4/3,-2/3$. Thus $a^2N^2\ge C_2r$ suffices, with
the cubic residual errors $O(r/a)$ made small by $C_0$.
Otherwise
$$
   a\lesssim\sqrt r,\qquad |p_h|\lesssim r+r^{h/2}a^{1-h}.          \tag{3}
$$
The integrated cost in $a,p_h$ is $O(r)$ for $h=1$,
$O(r\log(1/r))$ for $h=2$, and $O(r^{\gamma_h})$ for $h>2$
where $\gamma_h=h/(2h-2)$. For the last case cut at
$a=r^{\gamma_h}$ and integrate the indicated width beyond that cut.
This cost also gains $r^\alpha$ in the first row when $l=d$ by
the independent bound on $p_d$ in §1.

For $l<d$ the strict inequality $\gamma_h>(h+l)/L$ holds whenever
$h>2$. The closest case is $k=11,h=7,l=8$, with $7/12>15/26$.
For $l=d$ one has $\gamma_h+\alpha>(h+d)/L$. It suffices to
check $h=d-1$ by monotonicity, using the smaller $\alpha$ of the
two quartic types. The two checks are $5/8+1/7>11/17$ and
$4/7+1/10>17/26$. The logarithm for $h=2$ is harmless throughout.
For the second row one only needs $\gamma_h>h/L$. These observations
prove the first two rows, including their common factor $r^\omega$.

## 3. Eliminating the unrestricted last slot in the third row

For $Q\ne X^4$ discard also $a\le r^{2\alpha}$, at cost below
the claimed bound since $h+l<2d$. If $|q|\ge c_0$, then
$N\gtrsim(ra)^{-1/d}\to\infty$ and the normalized entry at $l$
is bounded by a constant times
$$
             r^{l/d}a^{l/d-1}=o(1),
$$
because $l\ge2$ and $2\alpha<2/(d-2)$. The $h,d$ pair suffices
since $a^2/r\to\infty$. The intermediate range was excluded
in §1. For $Q=X^4$ the low-coordinate bound in (1) works for
all $q$ and this preliminary step is unnecessary.

It remains to treat $|q|\lesssim r^{1+\alpha}$. If
$aN^d\ge C_3 r^\alpha$, this term and the $O(r^2)$ error in
its slot are negligible after normalization for sufficiently
large $C_3$. Keep $h,l$ and apply §2. The resulting exponents
suffice since $\alpha/d<1/L$ in both quartic types.
In the opposite case, for **both** $i=h,l$ one must have
$$
             |p_i|\lesssim r+r^{\alpha i/d}a^{1-i/d}.
$$
These widths yield the third row. None of (2), (3) or this
last restriction depends on the chosen value of $q$ after the
case split. Their union therefore bounds all bases with even
one failed $\lambda$.

The original estimates of CUBIC-PAIRS-67 follow from the same
proof by omitting the extra $p_d$ factor for (3) and using
$\alpha=2/(n-5)$, $\omega=0$ for $Q=X^4$. All assertions with
a fixed nonzero direction allow a neighborhood of that direction
by the corresponding sequential compactness argument. No uniform
constant across compact quartic families passing through $X^4$
is asserted in the two-nonconstant-slot case.
