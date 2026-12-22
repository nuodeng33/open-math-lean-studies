# A common codimension-one real coverage theorem at 32, 44 and 56

Use the [same-degree model](TYPICAL-COST.md). Let $Y$ be the
centered monic target. Set
$$
 I=\{3\}\cup\{5,\ldots,n-2\},\qquad
 R=\max_{i\in I}|Y_i|^{1/(n-i)},\qquad
 \beta=Y_{n-3},\quad \gamma=Y_{n-5},\quad \chi=Y_{n-7}.
$$
Consider the following five actual families.

| Degree $n$ | Products | Histories | $\beta$ | $\gamma$ |
|---:|---:|---|---|---|
| 32 | 6 | A, B and C separately | $Y_{29}$ | $Y_{27}$ |
| 44 | 7 | unique dominant history | $Y_{41}$ | $Y_{39}$ |
| 56 | 8 | history 39 | $Y_{53}$ | $Y_{51}$ |

**Theorem.** All remaining coefficients are unrestricted in the
following conclusions.

1. The **entire hyperplane** $\beta=0$ belongs to the Euclidean
   closure of the regular real outputs of the indicated history.
   At 32 it even belongs to the closure of the intersection of
   all three regular real images.
2. Every point of $\beta=0,\ \gamma\ne0$ is an **interior point**
   of this closure in the full target. In a neighborhood every
   target off the hyperplane has regular genuine programs. An
   explicit sufficient condition for regular exact evaluation is
   $$
                         0<|\beta|R^7\le 2^{-71}\gamma^2.          \tag{1}
   $$
   At 32 one may use $2^{-43}$ by [the sharper estimate](THIRD-DROP-32.md).
3. The closure of any open gap of the full budget is contained in
   $\gamma^2\le 2^{71}|\beta|R^7$, and the open gap itself avoids
   $\beta=0$. After centering and monic normalization a search for
   nonempty open gaps may fix $\beta=1$, by signed dilation.
   No claim is made that the remaining normalized space is covered.

Here regular means a full coefficient differential at a real
program, not a regular parametrization of the point in part 1 by
the limiting variables. The proof uses actual real signs, permits
parameters to diverge on approach, and continues to impose exact
degree on the entire approximating sequence.

[The signed scale and orientation calculation](SIGNED-SCALES.md)
continues a real inverse meromorphically through this entire crossing
where the fifth drop is nonzero, and separates five prefix shapes.
[Two additional real signs at the seventh drop](SEVENTH-DROP.md)
exclude every closest contact on this entire hypersurface, even
at the points with fifth drop zero.

## 1. The change of scale in the odd coordinates

Use a square centered chart $F$ in §2 with each coordinate given
its degree deficit as weight. For a row of degree $i$ the weight
is $n-i$. A coefficient of a degree-$j$ basis vector in a degree-$k$
expression has weight $k-j$. Every monomial of row $i$ has total
weight $n-i$, and odd inputs refer to odd **weights**.
Use $z(t)$ for $z$ with its odd inputs multiplied by $t$. Write
$$
 G_{t^2}(z)_i=
 \begin{cases}
   F_i(z(t))&i\text{ even},\\
   F_i(z(t))/t&i\text{ odd}.
 \end{cases}                                                       \tag{2}
$$
This is polynomial in $\omega=t^2$, extending in particular through
zero. At zero it is precisely the even output and the first odd
variation. The coefficient multiplication in the new variables
has the usual convolution except that an odd times odd product
gets the multiplier $\omega$. This follows by retaining a formal
symbol on each odd coefficient and squaring that symbol to $\omega$.
All polynomials in $X$ retain their complete degrees.

The key input, verified twice in §3, is an inverse in the full
target box
$$
  |\omega|\le 2^{-126},\qquad
  \|y-(e_{n-5}+a e_{n-3})\|_\infty\le 2^{-70},
                 \qquad 1/2<|a|<10 .                              \tag{3}
$$
For each chart there is one such $a$. The inverse for $G_\omega$
is real and regular with all guards in §2. The following exact
symmetry makes (3) available for **both signs** of $a$.
Give any input or output of weight $w$ the sign
$$
       (-1)^{w/2}\quad(w\text{ even}),\qquad
       (-1)^{(w-5)/2}\quad(w\text{ odd}).
$$
Write $S$ for the corresponding diagonal change. A monomial in
an output row of weight $w$ with $k$ odd factors picks up
$(-1)^{(w-5k)/2}$. Its power of $\omega$ in (2) is
$\lfloor k/2\rfloor$. Consequently
$$
                          G_\omega(Sz)=S G_{-\omega}(z).
$$
Row $n-3$ changes sign, row $n-5$ stays fixed, and all guards
remain valid. The signed calculation is a polynomial identity.
Only $\omega=t^2>0$ is used to realize programs.

Prove (1) by first taking $R=1$, using $R^{-n}Y(RX)$.
The condition is invariant and $\beta,\gamma$ are both nonzero.
Choose the sign of $a$ and the parameters
$$
                 s^2=\frac{\beta}{a\gamma}>0,\quad s>0,\qquad
                 t=s^5\gamma .
$$
Then $s^2\le2^{-70}|\gamma|$. Scale the target to $s^nY(X/s)$
and divide its odd entries by $t$. The two special normalized
entries are exactly $a,1$. All other active even entries are at
most $s^2$ in absolute value, and every remaining active odd entry
is bounded by $s^2/|\gamma|$. Also $0<t^2\le2^{-350}$.
The four entries at $0,1,2,4$ may be set to zero when present
and restored by readout. The inverse in (3) now gives a real
program by (2). The two diagonal changes at $t\ne0$ preserve
rank, as do both dilations. The readouts are triangular, so this
proves full regularity. Translation and leading normalization
restore the same assertions in the original coefficient space.

At $\beta=0,\ \gamma\ne0$, the weak upper comparison in (1) is
strict and stays so in a neighborhood. Take limits off the
hyperplane. Now approach $\beta=\gamma=0$ from these points.
This proves the whole theorem, including the joint assertion
at 32. Setting $\gamma=0$ directly in the division by $t$ would
not have been valid.

## 2. Genuine programs for the limiting calculations

At 32 use the 27 rows $I$ in
[the A chart](../degree32/function-field-abc/J14/README.md)
and [the B and C charts](../degree32/function-field-abc/J15/README.md).
[The full weight lists and guards](THIRD-DROP-32.md) specify
the input changes. In particular the two nontrivial triangular
denominators in A and the one in B or C are each linear in the
odd inputs, with even coefficients. At $t\ne0$ they are multiplied
by $t$ and remain nonzero. The ordered six-product formulas
therefore apply to the actual perturbed outputs.

For 44 and 56 use the following common normalized chart, with
$n-1$ entries including all four low readouts. Define
$$
\begin{aligned}
 H&=X^8+hX^6+vX^5+wX^3,\qquad d=a_1-h,\\
 T&=X^{12}+a_1X^{10}+(v+e)X^9+(w+dv+he)X^7
                              +bX^6+jX^5+kX^3,\\
 U&=(H,X^4,X^2),\qquad V=(T,H,X^4,X^2,1).
\end{aligned}
$$
The even list starts with $h,a_1,b$, the odd list with
$v,w,e,j,k$. For every occurrence of $[W]$ below use fresh
coefficients on the list $W$ in order from the even list,
and one fresh odd coefficient on $X$. In the order written take
$$
\begin{aligned}
 M&=T+[U],& R_0&=H+[(X^4,X^2)],& N&=[U],& K&=[U],\\
 A&=M^2-N^2+\kappa(R_0^2-K^2),& B&=MR_0-NK,\\
 F&=A+[(B,V)],& G&=B+[V],& Y&=FG+[V].
\end{aligned}                                                       \tag{4}
$$
The even parameter $\kappa$ follows $K$ and has weight eight.
$M,N$ have assigned degree 12, $R_0,K$ degree eight. Thus,
for example, the coefficient of $H$ in $K$ has weight zero.
The successive heads are $24,20,44$. For 56 append
$$
 D=T+[(U,1)],\qquad
                 Z=Y D+[(A,B,H,X^4,X^2,1)].                       \tag{5}
$$
The even and odd lengths are $(31,12)$ and $(41,14)$ respectively.
The square and product notation for $A,B$ is implemented by the
two genuine products in [CUBIC-LINE](CUBIC-LINE.md) since
$\kappa>0$. Equation (5) uses one further gate with $Y$ already
available. All lower-degree shifts in these formulas are old
readouts. The top two entries of each output are identically
one and zero.

Here are details of the prefix at finite $t$. Put $Q=X^4$,
$S_2=X^2$, $l=tX$. In the displayed $H,T$ multiply the five
odd entries by $t$. The third gate supplies $H$ by multiplying
$$
     (Q+\alpha S_2+\beta_0 l)(Q+\delta S_2+\gamma_0 l),
 \qquad
 \alpha=(h+1)/2,\quad\delta=(h-1)/2,\quad
 \beta_0=\alpha v-w,\quad\gamma_0=w-\delta v
$$
and subtracting $\alpha\delta Q+t^2\beta_0\gamma_0 S_2$.
Put
$$
 \begin{aligned}
 \Delta&=(h-2d)e+dv-w,\\
 b_0&=b+dh^2-t^2ve,\qquad j_0=j-dw+dhv,\\
 u_0&=(k-eb_0-dj_0+dhw)/\Delta,\qquad
 V_0=b_0+(h-d)u_0,\quad s_0=j_0+(v-e)u_0 .
 \end{aligned}
$$
The fourth gate and old readouts yield
$$
 T=(H+u_0Q+V_0S_2+s_0 l)(Q+dS_2+e l)
       -(dh+u_0)H-(dV_0+t^2we)Q-t^2s_0e S_2 .
$$
These are ordinary polynomial identities after clearing $\Delta$.
It is nonzero in the verified boxes and the sign change of §1
preserves nonvanishing. A zero of the limiting map at a failed
guard is not needed. Both actual operands of each gate in (4)
are real, with distinct positions supplied by positive spacing.

## 3. Two independent verifications

The table gives one initial solution per chart, with rounded
values in the last column for identification only. All indices
are zero-based. Replace the row $n-3$ by the fixed coordinate
equation, and target $e_{n-5}$ on the other rows.

| Chart | Fixed entry | Value | Computed coefficient at $n-3$ |
|---|---:|---:|---:|
| 32 A | 23 | 1 | $-8.25936$ |
| 32 B | 19 | 1 | $2.54602$ |
| 32 C | 19 | 1 | $1.77652$ |
| 44 | 24 | 1 | $0.768756$ |
| 56 history 39 | 24 | $-1$ | $1.54110$ |

The choice of scale matters in finding these points. For 44 and
56 a real least-squares solve at the even monomial first provides
an even base. Its odd linear response gives an initial trial for
the first variation. Eliminating coordinates with constant linear
pivots from the joint equations and fixing the coefficient of
$X^2$ in the old shift of $G$ avoids the collapsed solutions
encountered with fixed spacing. All numerical searches are used
only to propose the [32 seeds](odd-six-seeds.txt) and
[44 and 56 seeds](odd-flag-seeds.txt).

**Integer check.** Use [odd_six.py](odd_six.py) and
[odd_flag.py](odd_flag.py) with the [dyadic library](dyadic_chart.py).
The seeds have units $10^{-16}$ at 32 and $10^{-15}$ at 44 and 56.
Five integer Newton proposals on the replacement system at
$\omega=0$ give points $z_0$. Verification there uses radius
$2^{-52}$. For the full box proof take the exact dyadic central
value $a$ printed as a numerator over $2^{224}$ in the replays.
The rounding of that proposal is harmless since the full residual
is recomputed with this value.

For every $|\omega|\le2^{-126}$, on the maximum norm box about
$z_0$ of radius $b_*=2^{-48}$ the check uses a fixed matrix $P$
and verifies, with $y_*=e_{n-5}+ae_{n-3}$,
$$
 \|P\|_\infty<2^{20},\quad
 \|P(G_\omega(z_0)-y_*)\|_\infty<2^{-80},\quad
                    \|I-PDG_\omega\|_\infty<1/4 .
$$
All guards have absolute value greater than $1/64$, with positive
spacing where required. For every target perturbation in (3),
$2^{-80}+2^{20}2^{-70}+b_*/4<b_*$. Thus the preconditioned
fixed-point map is a strict contraction into the box, and both
the derivative and the preconditioner are invertible. This
calculation by itself suffices.

**Separate check.** At 32 [odd_six_arb.py](odd_six_arb.py) uses
interpolation in the odd parameter and shifted blocks of $X$ for
the Jacobian as described in [the six-product calculation](THIRD-DROP-32.md).
At 44 and 56 [odd_flag_reverse.py](odd_flag_reverse.py) uses
the original real products and the exact rational prefix
identities above. It propagates derivatives in reverse over
352-bit Arb balls. The symbol $\epsilon$ with $\epsilon^2=\omega$
is packed at offset 80. Products reduce blocks two and three by
the relation. No ordinary degree can cross a block, even before
the cancellation in $B$, since all parse-tree degrees are at
most 60. The same bound holds in the reverse sweep by marking
one scalar leaf in each term. The check tests the inverse with
the fixed entry removed and also the full derivative. It then
checks the whole signed range $|\omega|\le2^{-68}$ with target
radius $2^{-62}$ for its own indicated rational centers, which
are also in the required range. Thus the proof of (1) can use
either implementation.

Run with assertions enabled. The two integer tests need only
standard Python. The other two need python-flint.

~~~sh
python -B odd_six.py
python -B odd_six_arb.py
python -B odd_flag.py
python -B odd_flag_reverse.py
~~~

[Six-product replay](odd-six-replay.txt) and
[seven- and eight-product replay](odd-flag-replay.txt).

## 4. A cross-budget consequence and the remaining issue

For centered monic targets multiplication by $X^{12}$ and the
addition of an arbitrary remainder of degree at most eleven
preserve the top drops three and five exactly. Thus at $\beta=0$
the source and the whole comparison fiber lie in their respective
closures, independent of the other entries. In (1) the same
statement holds with regular exact programs when each side meets
its own bound on $R$. The radii can change under extension and
arbitrary remainders are not covered by that last claim.
The exclusion applies to **all** program gaps, because each
tested history supplies genuine programs by itself.

The argument gives no comparison of nonempty gaps on the remaining
slice $\beta=1$. In particular the [three cost bits](TYPICAL-COST.md)
are still undetermined. The loss of one high row in this method
has an exact symmetry cause. An attempt to use a regular preimage
of $e_{n-3}$ alone in $G_0$ fails at a nontrivial scale orbit.
Dilate inputs by their weights and rescale all odd inputs by the
inverse cube of that dilation. This fixes the proposed output
and yields a kernel vector unless all active input weights
are zero after the modification. At 44 and 56 $\kappa>0$ excludes
a fixed point, and at 32 the nonzero $q$ guard does so. The
two unequal odd weights in (3) avoid this defect.
