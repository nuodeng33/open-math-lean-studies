# Two inequivalent third spaces on every mixed exterior

Work in the centered monic model with the notation of [MIXED-PLANES](MIXED-PLANES.md).
Write $D=n/2-3$. For $\beta=Y_{n-3}\ne0$ put
$$
 b=|\beta|^{2/3},\quad e_i=|Y_{n-2i}|^{1/i},\quad
 t_i=|Y_{n-3-2i}/\beta|^{1/i},\quad 1\le i\le D .
$$
Choose any $1\le k\le D$, and choose $j$ from the following table.
Write $Z=Y_{n-3-2j}$, so $Z=\gamma$ or $\chi$.

| $j$ | 32 | 44 | 56 |
| --- | --- | --- | --- |
| 1 | A, B, C | dominant | 39 |
| 2 | B | dominant | 39 |

Put
$$
 L=\max(e_k,t_j),\qquad
 R=\max\{b,\max_{i\ne k}e_i,\max_{i\ne j}t_i\}.
$$

**Theorem.** If $L\ge2^{384}R$, every history in the indicated
entry has two regular genuine programs with affinely inequivalent
third spaces. The affine changes of input may be chosen independently.
At 32 in the first row, the resulting **six** choices can all be
made simultaneously pairwise inequivalent.

There is a joint version for one target at each of the three budgets.
Use one row of the table, allowing $k$ to differ between budgets.
Assume the displayed size condition separately at each degree.
For the first row require the same $\gamma^3/\beta^5$ across budgets.
For the second row require the same $|\chi|^3/|\beta|^7$. Then **ten**
choices in the first row, or **six** in the second, are pairwise
inequivalent. For example the equalities of ratios hold on a chain
obtained by multiplication by $X^{12}$ and addition of any ordinary
division remainders. The size conditions still have to hold.
Only targets using the vertical construction in §3 actually need the
equality of ratios with one another.

The claim concerns the exhibited programs. Other programs may have
coincident prefixes. Differences of invariants can become arbitrarily
small in a limiting argument.

## 1. The even axes and the reflected solutions

A monic centered octic in a third space of the indicated types has
three intrinsic entries
$$
                  z=(h,v,w)=(H_6,H_5,H_3).
$$
In an arbitrary affine frame first make the octic monic and center
by its own seventh coefficient. Corrections by the previous space
then cannot change these three entries. A real affine input change
acts by $(h,v,w)\mapsto (d^2 h,d^3 v,d^5 w)$ for a real $d\ne0$.
This is the same calculation as in [ODD-PREFIX-SEPARATION](ODD-PREFIX-SEPARATION.md).

Consider first the case $e=e_k\ge 2^{-118}L$. Use $e^{-n/2}Y(\sqrt e X)$
and suppress the four free readouts. The normalized even axis has
value $\pm1$ in row $n-2k$. Every other normalized active even
entry is bounded by $R/e\le2^{-266}$. Write
$$
                  p=\beta/e^{3/2},\qquad q=Z/e^{3/2+j}.
$$
We have
$$
 |p|\le (R/e)^{3/2},\quad
 |q|\le(R/L)^{3/2}(L/e)^{3/2+j}\le2^{-163}.
$$
Every remaining odd entry is bounded by $2^{-266}|p|$.
The estimates allow the axis of either sign and the four low readouts
are arbitrary. In the full charts used for 44 and 56 the low entries
are set to zero before normalization. The independent final readouts
are restored after all tests.

Use the regular inverse branch at that even axis on the target
box of radius $2^{-156}$ verified in §2. For the normalized
target $y$ and its reflection $\bar y$ the same branch gives
programs. Reflect the second program back. These are both genuine
inverses for the initial target. Since reflection and normalization
of the input are themselves affine transformations, it suffices
to distinguish the third spaces of the programs for $y,\bar y$
before either operation is undone.

On the chosen inverse neighborhood let $v_0$ be the dyadic center
of the source interval for $v$. The whole source box has $v$ with
the same nonzero sign. The two functions
$$
       \Psi=\big(h(v_0/v)^{2/3},\quad w(v_0/v)^{5/3}\big)             \tag{1}
$$
are invariants there. Indeed any dilation identifying two triples
in the box has to be positive. Regard $\Psi$ as a function of
the target via the regular inverse.

There is a fixed two-by-two matrix $C$, depending on the axis and $j$,
such that on the whole inverse box
$$
 \|C D_{p,q}\Psi-I_2\|_\infty<1/4,\qquad
                   \|C D\Psi\|_\infty<2^{60}.                     \tag{2}
$$
Integrate $C D\Psi$ on the straight segment from $\bar y$ to $y$.
The two special changes are $2p,2q$ and the other changes have
maximum magnitude at most $2\cdot 2^{-266}|p|$. Thus
$$
 \left\|\tfrac12 C(\Psi(y)-\Psi(\bar y))-(p,q)\right\|_\infty
 \le \big(\tfrac14+2^{-206}\big)\|(p,q)\|_\infty .
$$
Since $p\ne0$, this proves inequivalence in the even-axis case.
In particular the argument is uniform even when the normalized
odd entries are arbitrarily small. The reflection alone would not
suffice, since at the unperturbed axis it is an affine identification.

## 2. Verification of (2)

Run [mixed_axes_rank.py](mixed_axes_rank.py) with the modules and tables
of [ALL-LINES](ALL-LINES.md), [J15](../degree32/function-field-abc/J15/README.md) and [THIRD-DROP-32](THIRD-DROP-32.md). See the [replay](mixed-axes-rank-replay.txt).
The 166 cases use every signed even axis, $26$ per history at 32,
$38$ at 44, and $50$ at 56. The source boxes have radius $2^{-120}$
in maximum norm. Six midpoint Newton steps propose their centers.
With 320-bit Arb at each box, the preconditioner $P$ is the midpoint
inverse at the center. The checks give
$$
   \|P\|_\infty<2^{32},\quad
   \|P f_{\rm center}\|_\infty<2^{-122},\quad
             \|I-PJ\|_\infty<1/4
$$
for the residual against the given axis and the whole interval
derivative $J$. This proves a strict contraction into the box
after a target change of at most $2^{-156}$, since
$2^{-122}+2^{-124}+2^{-122}<2^{-120}$.
All needed guards remain nonzero. Thus the chart derivative is
invertible on this box and the unique root in the box supplies a
regular inverse branch on the full target neighborhood. At 32
the code takes the full derivative of the ordinary map using the
odd interpolation at parameter one. At 44 and 56 it uses the
original real products and the reverse derivative.

For each $j$, the three-by-three determinant with columns
$$
 (2h,3v,5w)^\mathsf T,\qquad
          (J^{-1})_{z,p},\qquad (J^{-1})_{z,q}
$$
has absolute value greater than $2^{-18}$ by interval evaluation.
For the quantitative estimate differentiate (1) by using the same
enclosure of $J^{-1}$. For $a=h,w$ and $s=2/3,5/3$ respectively
the row is
$$
          (v_0/v)^s\big(da-s(a/v)dv\big).
$$
For $C$ take the midpoint of the interval inverse of those two rows
restricted to the columns $p,q$. The two bounds (2) are tested
directly. The code also verifies $v\ne0$ and pairwise disjoint
enclosures for
$$
                              I=h^3/v^2                             \tag{3}
$$
on all 166 source boxes, with $|I|<2^{80}$. The invariant (3)
is unchanged by reflection. Thus it separates both choices from
either choice at any of the other axes, including other histories
and degrees. Within a single axis box one uses (2).

## 3. The vertical case

In the remaining case $e_k<2^{-118}L$ we have $L=t_j$. Take the
charts $G_\omega$ of [THIRD-DROP](THIRD-DROP.md). Independently of all other entries,
§4 gives the following regular inverse boxes.
$$
     |\omega|\le2^{-170},\qquad
       \|y-(a e_{n-3}+e_{n-3-2j})\|_\infty\le 2^{-112},
       \qquad 1/32<|a|<10 .                                       \tag{4}
$$
There are two centers for each history when $j=1$, and a center
for either sign of $a$ for each history when $j=2$.

Use the signed scale of [SIGNED-SCALES](SIGNED-SCALES.md) with third drop and choose
$$
              \lambda^j=\beta/(aZ),\qquad c=\beta/a.
$$
When $j=2$ choose the sign of $a$ to allow real square roots.
We have $|\lambda|\le32/L$. Multiplying each active even entry at
drop $2i$ by $\lambda^i$ bounds its absolute value by
$(32\cdot2^{-118})^i\le2^{-113}$. The normalized third and selected
odd entries are $a,1$ exactly. The other odd entries after
multiplication by $\lambda^i/c$ have modulus at most
$10(32 R/L)^i$. Finally
$$
                |\lambda^3 c^2|\le32^5(R/L)^3<2^{-170}.
$$
Thus (4) applies with $\omega=\lambda^3 c^2$.
All guards persist. The signed rescaling is real and invertible,
including when $\lambda<0$, and restores the genuine regular programs.

In terms of the normalized octic entries $h,v$, the actual invariant
(3) is $I=h^3/(\lambda^3 c^2v^2)$. Hence
$$
\begin{array}{ll}
 j=1:& I=\dfrac{\gamma^3}{\beta^5}\dfrac{a^5h^3}{v^2},\\[5pt]
 j=2:& I^2=\dfrac{|\chi|^3}{|\beta|^7}
                               \dfrac{|a|^7 h^6}{v^4}.
\end{array}                                                       \tag{5}
$$
At $j=1$ use both choices of $a$. The last factors in (5) lie in
disjoint intervals on the ten boxes. At $j=2$ use the same center
and both signs of $\lambda$. The restored $H_6=h/\lambda$ has
opposite signs on the two branches, since the normalized $h$
keeps one strict sign. For distinct histories the last factors of
the squared invariant in (5) are separated, even allowing either
of the two choices of center. This gives simultaneous separation
under the common-ratio hypotheses.

Finally vertical and ordinary solutions cannot coincide up to
an affine change. Each last factor in (5) has absolute value above
$2^{-80}$. The first factors have absolute values $(L/b)^3$
and $(L/b)^6$ respectively. Since $b\le R$, the vertical solutions
have $|I|>2^{80}$. This completes the proof of all assertions.

## 4. Vertical verification

Run [mixed_vertical.py](mixed_vertical.py) and see the
[replay](mixed-vertical-replay.txt). In addition to the
THIRD-DROP and [SEVENTH-DROP](SEVENTH-DROP.md) proposals, the checker uses
[five more rows](mixed-vertical.txt). Each new row begins with
the chart name, the zero-based coordinate temporarily fixed
and its value $1$ or $-1$. All other entries are the ordinary
coordinate proposals in units of $10^{-16}$. The additional
center for A comes from the $U=0$ part of [A-ALL-ANGLES](A-ALL-ANGLES.md).
The other proposals were obtained by solving the first variation
with one even coordinate fixed and one high odd row free.
No numerical continuation is assumed.

After five midpoint proposals on this replacement system, take
the dyadic midpoint of the omitted third-drop row as $a$.
The actual verification uses the full square derivative and
the target in (4). With $r=2^{-80}$, interval parameter
$|\omega|\le2^{-170}$, and a midpoint preconditioner $P$,
the normalized guards have magnitudes above $2^{-20}$
with positive spacing when required. The checks give
$$
 \|P\|_\infty<2^{30},\qquad
 \|P f_{\rm center}\|_\infty<r/4,\qquad
                      \sup\|I-PJ\|_\infty<1/4 .
$$
As $r/4+2^{30}2^{-112}+r/4<r$, this proves (4).
The interval tests of the last factors of (5) use the full
source boxes. As in the ordinary tests the computation uses
320-bit Arb with Python assertions enabled.

## 5. Two target entries are local coordinates for affine prefix shapes

The same box computation has a consequence for **all** perturbations
of the two selected odd rows with other rows fixed. It applies at
every one of the 166 signed even axes, for either choice of $j$
(including A and C at the seventh drop in this axis statement).
Write $s=(p,q)$ and $u$ for the remaining normalized entries.
Let $\Phi=C\Psi$ on the inverse branch in §1. On its whole target
box one has, in the maximum norm,
$$
 \frac34\|s_2-s_1\|\le
 \|\Phi(s_2,u)-\Phi(s_1,u)\|\le\frac54\|s_2-s_1\|.
$$
Indeed integrate (2) along the segment as in §1, using the same
preconditioner. The two ordinary invariants in (1) also determine
the affine orbit on this patch. A common sign of $v$ fixes the
real dilation to match $v$, after which equality tests just $h,w$.
Thus the shape varies through a two-dimensional open set over the
interior of this target slice. No fixed affine orbit of third
spaces can work at two distinct rows of this slice **on the
specified branch**.

If other coordinates can change, any coincidence of those orbits
on that branch requires
$$
             \|s_2-s_1\|\le (4/3)2^{60}\|u_2-u_1\|.
$$
This follows by varying the remaining entries on a second segment
in the same box. These inequalities govern a chosen inverse branch.
They do not exclude additional competing inverses or create an
open gap in the full budget.
