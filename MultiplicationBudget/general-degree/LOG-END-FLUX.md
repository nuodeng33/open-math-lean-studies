# An oriented imbalance of logarithmic ends at a fixed real 44 target

This note uses [LOG-WINDING](LOG-WINDING.md) §§1–3,
[MARK-CUTS-44](MARK-CUTS-44.md) and the degree calculation in
[LOG-INFINITY-DEGREE](LOG-INFINITY-DEGREE.md) §§1–2. The target is fixed, monic,
centered, real and general. All markings are real unordered
input pairs. The curve $\Gamma_Y$ includes the genuine infinite
position of MARKED-CURVE. No cut is made at such a position when
following a component.

## 1. Which ends are counted

Let $\mathcal C$ be the oriented log curve of LOG-CONE-44 and
write $u_{\rm arc}$ for a local positive coordinate on it.
Use $\sigma=\operatorname{sgn}h$, $k=(U,D)$, $q=(i,j)$,
$q_3=Di+Uj$ and $w_*=q-q_3k/h$. Put
$$
          B=a_0\det(k,q)\mathfrak l=\mathcal D_0/h
$$
with the expression of LOG-INFINITY-DEGREE (1) at apparent poles.
Let $N_\sigma$ be the number of real points $h=R_0=0$ with
$\operatorname{sgn}(-R_1)=\sigma$. Let $I$ be the step function
in LOG-MARK-44 (5), and $\delta$ the minimum of the first
square-coordinate quadratic of the varying weak pencil.

An **ordinary LOG end** means an end on the weak family of
LOG-CONE-44 §6 at a finite point of $\mathcal C$ where
$h\Phi a_0\ne0$, with $z=1/s\to0$. We count both sides
$\varepsilon=\operatorname{sgn}\delta$. At a fixed limiting
foot there are the following possibilities.

* **Finite first position.** The foot is a true limiting mark
  of LOG-MARK-44. There is exactly one end on each side.
  With $I^-,I^+$ denoting its adjacent levels, the eventual
  value of the integer of MARK-CUTS-44 (2) on the end is
  $$
       E_\varepsilon=-\sigma(I^-+I^+
                                   +\varepsilon\operatorname{sgn}B).
                                                                    \tag{1}
  $$
* **First position going to infinity.** The foot is a zero
  of $B$. There is exactly one end on each side, and
  $$
                       E_\varepsilon=-2\sigma I .                   \tag{2}
  $$
  The positions are actual finite positions for nonzero small
  $z$ and have reciprocal of order six in $z$.
* There are no other ordinary LOG ends. The two kinds do
  not occur at a common foot for a general target.

Call every remaining end **unclassified**. This term does not
postulate a particular degeneration. It allows unbounded quartics,
loss of $h$, failures at $\Phi a_0=0$, and any approach not contained
in the ordinary weak charts specified above. The calculation below
does not claim that LOG exhausts the real ends. The separate
[constant-dominant calculation](CONSTANT-ENDS-44.md) proves
that in its regime the other ends cancel level by level.
For finite ratios see [CUBE-ENDS-44](CUBE-ENDS-44.md) and
[branch I](CUBE-FIRST-44.md).

Orient $\Gamma_Y$ as in §3. For each end write $o=+1$ if the
orientation goes out toward this end, and $o=-1$ otherwise.
The following table gives the sum of $o$ on the ordinary LOG ends,
at each fixed sign $\sigma$. Unlisted levels have zero sum.

| Level $E$ | $\delta>0$ | $\delta<0$ | Both sides |
|---|---:|---:|---:|
| $-2\sigma$ | $-2$ | $0$ | $-2$ |
| $0$ | $N_\sigma-1$ | $N_\sigma+1$ | $2N_\sigma$ |

In particular the imbalance of two units at $-2\sigma$ is
unconditional, independent of all lower data and of $N_\sigma$.
Both the finite and the infinite first positions are needed in
the table. Computing only one type need not give the entry shown.

## 2. Local classification and the integer levels

For unmarked weak data use the degree-seven pair (1) of
REAL-MARK-WINDING **before** the first linear factor is removed.
Write it as $(F_1,F_2)$ and keep its position variable $\lambda$
shifted as in LOG-WINDING. In the reciprocal chart $x=1/\lambda$
the expansion of LOG-WINDING §3 gives
$$
 \begin{split}
 F_1(1,0)&=-8\tau_0 B z^3/(h a_0)+O(z^4),\\
 F_2(1,0)&=O(z^6),\\
 \partial_x F_2(1,0)&\longrightarrow
                 16(\|w_*\|^2+\det(k,q)^2)>0 .                  \tag{3}
 \end{split}
$$
The first formula holds also at $\det(k,q)=0$ by the polynomial
expression for $B$. The strict inequality holds everywhere
needed on a general curve, since its failure requires $q=0$ or
$q$ proportional to $k$ with $2UD=h$. These are at least two
independent conditions in the unrestricted curve incidence
of LOG-MARK-44 §2.

At a general foot away from finite marks and zeros of $B$, the
unmarked full-position projective degree on the respective small
side is therefore
$$
                W_\varepsilon
           =-\sigma(2 I+\varepsilon\operatorname{sgn}B).            \tag{4}
$$
In detail the finite part has degree $-2\sigma I$ by
LOG-WINDING (3). The infinity contribution is the extra turn
of the simple root in (3), using
$\delta=-4a_0\tau_0 z+O(z^2)$ and the position orientation
of decreasing $x$. In (4) one initially takes an ordinary foot
with $ij\det(k,q)\ne0$. The signs and integer on its right
extend across all other regular parts by the step-function
calculations of LOG-MARK-44 and LOG-INFINITY-DEGREE.

Here are details excluding hidden additional ends. A bounded
trial position in the limit has $p_{\rm sq}=\lambda^2$. A zero
of the residual pair at $\lambda=0$ would require at least two
independent conditions on the curve incidence by the $p=0$
analysis of LOG-WINDING §1. At any nonzero position $w=0$
and $B_*=0$ is likewise excluded by the independent coordinates
there. Thus a finite limit must be an actual limiting mark.
LOG-MARK-44 gives its uniqueness and transverse lifting through
both signs. Exclusion of $B=0$ at a finite mark follows by the
independent row $Y_{15}$.

For an unbounded position first solve $F_2=0$ for $x=O(z^6)$.
Substitute in $F_1$ and divide by $z^3$. Its limit by (3) is
a unit times $B$. Every zero of $B$ is simple and has
$h a_0\Phi\det(k,q)\ne0$ with the two additional position guards
by LOG-INFINITY-DEGREE §2. Thus near such a zero there is a unique
candidate for each nonzero small $z$ by the implicit function
theorem. The rescaled square equations of LOG-PAIR-44 §3
apply directly with the curve coordinate as the last unknown:
after the two linear eliminations there the last equation at zero
is $\mathfrak l=0$, with nonzero derivative along the curve.
Neither equation requires a finite first mark to be imposed.
This gives an actual mark with reciprocal $z^6 a_\infty b_\infty$,
both factors nonzero at the limit. It supplies exactly the
candidate just obtained. Alternatively the positive first square
and the nonzero vector $w$ on this solution give the real
reconstruction of REAL-MARK-WINDING §2.

Across either kind of event use small **fixed $\delta$** and
increase $u_{\rm arc}$. The marked point is the only zero of
the unmarked pair in the corresponding neighborhood. The
projective degree of the pair with that first linear factor
removed is the average of the two neighboring degrees, by
the simple root argument of LOG-WINDING §2. No other real
zeros enter: at the limiting event the compact position line
away from its isolated zeros has a nonzero pair, and (3)
controls the infinity chart. At a finite event one must also
keep the extra, nonvanishing pass at infinity from (3).

For $\delta<0$ the small excluded interval about $\lambda=0$
causes no change to the signed crossing count defining $E$.
Indeed at its limiting center we have
$$
                 X(0)=32ij\det(k,q)/h\ne0 .
$$
The nonzero factors follow from the general finite and infinite
mark tests, using the free $q$ at zeros of $B$. The first linear
factor is nonzero at that point in the position line for either
type of mark. Thus there is no lost vertical crossing on the
excluded interval for sufficiently small $z$. This proves
(1),(2) on both sides. In particular the change at a finite
event is not erased by cutting out the negative part of the
quadratic.

## 3. A common orientation for the two tails

We justify that the following choice of orientation really is
consistent on the entire sign part of the actual marking curve.
The desired convention on the weak surface is that
$(u_{\rm arc},\delta)$ is positive near **all** ordinary LOG ends
at fixed $\sigma$. Then on the marking curve use the orientation
induced by the two residual rows in the weak surface times the
oriented trial position, when $p_{\rm sq}>0$ and $w\ne0$.
This is a global orientation after the fixed-sign adjustment of
REAL-MARK-WINDING §4, even through genuine infinite positions or
$A=0$. The following sign check for the weak surface is important
because the two large original shifts change signs.

First use the centered coordinates of LOG-CONE-44 §§5–6 to
describe the weak solution surface as a regular zero set.
The independent coordinates before the remaining equations are
$$
 (d,e,c),\quad H_4,H_2,H_1,\quad
 (\widehat G_j)_{j\in\{0,\ldots,14\}\setminus\{0,8\}},\quad s,b .
$$
Here $G=\widehat G+sH+b$ and
$\widehat G_8=S_8,\widehat G_0=S_0$.
These 21 coordinates can be used for the equations of the weak
surface globally on the $h\ne0$ locus, without requiring
$s,b$ nonzero. Indeed the three upper relations determine the
octic slots $6,5,3$, the quartic $W=[Y/G^2]_+=L+c$ fixes the
16th slot of $G$ with constant nonzero slope, and the remaining
required high slots $18,17,15$ are those of $S$. The monic
quotient $F=[Y/G]_+$ and the old readout are then forced.
The 19 remaining equations consist of the three high reductions
of $F$, the two residues of $F,G$ over $H$, the projection of
the residual onto the 13 nonpivot slots through 18 and its row
19. These reductions are ordinary triangular eliminations with
nonzero pivots on $h\ne0$, as in LOG-CONE-44 §5 and
PENCIL-44. They therefore give the weak surface its regular-value
orientation. Their order can be fixed once and for all. In the
first five equations $s,b$ do not enter by the exact identities
of LOG-CONE-44 §6.

On going to the regular equations (9) of that note, each of the
13 projected rows is multiplied by $-1/b$. The row 19 of
$Y-FG$ is already
$$
             \operatorname{res}(Y/\widehat G)-s\,\ell(N).
$$
The subsequent substitutions in the projection and the last
equation are additions of multiples of the other rows, with no
additional rescaling. In particular the last row is **not**
divided by $s$. To check the triangular step, the three slots
$18,17,15$ are unchanged by removing the term involving $P$
in (8) because $P$ has degree 12. The added $\mathcal L$
terms have order at most six. After this use the projected
rows in $\ell(N)$, with $\ell$ zero on old vectors and on
$\mathcal L$ terms. The substitutions also preserve orientation
if made modulo the first five equations. Hence the sign of
this equation change is $-\operatorname{sgn}b$.

The change $(z,\tau)\mapsto(s,b)=(z^{-1},z^{-3}/\tau)$ has
Jacobian $z^{-5}/\tau^2$, of sign $\operatorname{sgn}s$.
Together with the equation change this contributes
$-\operatorname{sgn}\tau$ up to an overall convention. At zero,
the triangular elimination of the 13 coefficients and the three
octic entries has sign constant for fixed $\sigma$. This uses the
two projected multiplication determinants of LOG-CONE-44 §5 and
the constant remaining pivots. The two remaining residues reduce
to $f_1,f_2$ by a nonsingular triangular change with determinant
of constant sign on the same sign part. The last derivative in
$\tau$ is $-h a_0$. Thus the sign relating the original weak
orientation to $(u_{\rm arc},z)$ is, up to a fixed sign on the
whole $\sigma$ part,
$$
            \operatorname{sgn}(\tau_0 h a_0)=\operatorname{sgn}\Phi .
$$
Finally $\partial_z\delta=-8\Phi/h$ at zero. Hence the change
to $(u_{\rm arc},\delta)$ has sign constant on each $\sigma$
part, allowing the convention at the start of this section.
No global parametrization of the weak surface by log coordinates
is used.

With this convention, at a primary marking let
$\zeta=\operatorname{sgn}\det D_{u_{\rm arc},\lambda}(F_1,F_2)$
at fixed $\delta$ in an oriented local position chart.
The jump in (4) as $u_{\rm arc}$ increases is $2\zeta$.
The positive tangent to the marking curve has $\delta$
velocity of sign $-\zeta$, because the ambient coordinates are
$(u_{\rm arc},\delta,\lambda)$ in that order. The orientation
toward the end has $\delta$ velocity of sign $-\varepsilon$.
Consequently
$$
                    o=\varepsilon\,\zeta
                      =\varepsilon\,\operatorname{sgn}
                                  (\Delta W_\varepsilon).         \tag{5}
$$

## 4. The count at each level

The only jumps of (4) are the transverse finite marks of
LOG-MARK-44 and the simple zeros of $B$. Each jump has size
two. The end's level is the average of the adjoining values.
For any even integer $L$, summing $\operatorname{sgn}
(\Delta W_\varepsilon)$ over jumps with average $L$ is therefore
the oriented sum of $\mathbf1_{\{W_\varepsilon>L\}}$ at the ends
of the log curve. Closed components contribute zero. This is
a one-dimensional telescoping identity and makes no assumption
about pairing on the actual marked curve.

For the four unbounded quartic ends in LOG-CONE-44 §2 the
entries in the established order are
$$
\begin{array}{c|cccc}
 &1&2&3&4\\ \hline
 \text{outgoing orientation on }\mathcal C&-\sigma&\sigma&-\sigma&\sigma\\
 I&0&1&0&1\\
 \operatorname{sgn} B&-&+&+&+\\
 W_+&\sigma&-3\sigma&-\sigma&-3\sigma\\
 W_-&-\sigma&-\sigma&\sigma&-\sigma
\end{array}
$$
Here the signs of $B=\mathcal D_0/h$ are those of LOG-INFINITY-DEGREE
after removing the extra factor $h$. At each of the $N_\sigma$
bounded-quartic locations, the two ends have opposite outgoing
orientations $\eta=\pm1$ on $\mathcal C$, $I=0$ and
$\operatorname{sgn}B=-\sigma\eta$. Indeed
$\operatorname{sgn}\mathcal D_0=\operatorname{sgn}(c\Delta_0)$
there and $\eta=-\operatorname{sgn}(c\Delta_0)$, where
$\Delta_0$ denotes the determinant of LOG-MARK-44 §4.
Thus $W_\varepsilon=\varepsilon\eta$ on this pair.
The unbounded-end sums at $L=0$ are $-1$ for both $\varepsilon$,
and the bounded pairs contribute $\varepsilon N_\sigma$.
At $L=-2\sigma$ the unbounded ends contribute $-2$ for
$\varepsilon=+1$ and zero for $\varepsilon=-1$. All other
sums vanish. Multiplying by $\varepsilon$ from (5) proves
the table in §1.

An optional refinement uses the exact equation
$h=(7/11)UD+h_*$ on the entire weak surface. Whenever $\sigma$
is opposite to the sign of $h_*$, the sign of $U$ is fixed on a
connected marking component. All four unbounded quartic ends
have $U>0$. In the table restricted to $U>0$ replace $N_\sigma$
by the number $N_{\sigma,+}$ of bounded-quartic pairs on that
side. At $U<0$ only bounded pairs remain: both sides together
give $+2N_{\sigma,-}$ at level zero and zero elsewhere.

## 5. Necessary compensation and which test can detect a true pair

The full real marking curve is a semialgebraic one-manifold.
Each component is a circle or has two ends. The latter are counted
with their outgoing signs. It follows already that the number
$U_\sigma$ of unclassified ends is at least
$$
                            2|N_\sigma-1| .
$$
In the separated $U<0$ chamber above, the analogous bound is
$2N_{\sigma,-}$. These bounds require no assumption about true
double points. Every end has a stable integer $E$ of absolute
value at most four, since the finite exceptional events and
genuine pairs are avoided eventually by MARK-CUTS-44.

Suppose now there is **no** genuine pair. Along any oriented
component $E$ changes only by the unit jumps $-b_e$ at the
zero-square events. At every level cut $r+\tfrac12$ with
$-4\le r\le3$ one therefore has the necessary balance
$$
 \begin{aligned}
 -2\,\mathbf1_{\{-2\sigma>r\}}
 +2N_\sigma\,\mathbf1_{\{0>r\}}
 +\sum_{\text{unclassified ends}}o\,\mathbf1_{\{E>r\}}
  =-\sum_{\substack{\text{events }e\\
     \min(E^-_e,E^+_e)=r}} b_e .                              \tag{6}
 \end{aligned}
$$
The total number of events is at least the sum of the absolute
values of the eight left sides. A simpler bound, writing
$B_\sigma$ for the number of these events, is
$$
                           U_\sigma+B_\sigma\ge 2N_\sigma+2 .
$$
Use the one-Lipschitz function $g(x)=\max(-1,\min(1,1+\sigma x))$.
Its oriented sum over the known ends is $2N_\sigma+2$ by the
table, the unknown terms each cost at most one, and each
event changes it by at most one.

The **arc** conclusion is more specific. At least two more
ordinary LOG ends at $E=-2\sigma$ are incoming than outgoing.
At least two of these incoming ends, on distinct components,
cannot run to ordinary LOG ends at the same level. On the
no-pair hypothesis each must either run to an unclassified end
or undergo boundary events. If the other end is also ordinary
LOG but at a different level, it needs at least two unit events.
More exactly the net signed boundary sum on that whole component
must equal the initial minus the final level. For any selected
end-to-end arc which violates this transport, MARK-CUTS-44
forces a true pair with exactly one mark on the arc.

One must exercise care with totals: the two marks of the same
true pair have opposite signed jumps. At ordinary transversal
double values the jumps even run across the same two levels in
opposite directions. Indeed on the common pencil the homogeneous
pair before division contains both linear factors. Removing both
gives the same baseline for the two marks. At the other simple
root the crossing contributes opposite unit corrections to the
baseline on the two sides. Equivalently the local two-crossing
picture in the weak surface has four sector levels, with opposite
edges carrying the corresponding differences. Thus a total
balance over all components can lose the very double points
one seeks. Formula (6) by itself should not be expected to
distinguish existence. The nonzero entry at $-2\sigma$ supplies
a prescribed class of arcs that must continue beyond the known
ends, not a proof of nonzero degree on one completed arc.

[Symbolic and sign checks](check_log_flux.py) and the
[local replay](log-flux-replay.txt) use the four universal
signs from [the degree calculation](LOG-INFINITY-DEGREE.md)
and the index values of [LOG-MARK-44](LOG-MARK-44.md).
These finite tests check the jump factors and the displayed
sums, without searching for the actual arcs of a target.
