# Counting genuine pairs at 44 without cancellation on a component

Fix a general centered monic real target $Y$ of degree 44.
Use [the single-marking curve](MARKED-CURVE.md) and the notations
and orientation of [REAL-MARK-WINDING](REAL-MARK-WINDING.md).
Let $n_{++}(Y)$ count unlabelled genuine pairs of distinct positions,
so a positive count supplies actual seven-gate programs.
Two factorizations at a single position are explicitly excluded.

We give an integer test on the **single** real marking curve.
It involves a list of signed events at zero of the square coordinate
and signs at roots of a quartic. It can force a real pair even when
both marks belong to the same connected component, or when all
component degrees vanish. In particular:

* On any compact oriented arc with ordinary ends, let $b$ be the
  signed sum in §2 on the arc. If $|b|>8$, then a genuine pair
  exists. The test uses only zero-square events, without a search
  for the second position. At most eight units of this sum can be
  absorbed by the two ends of an arc devoid of true pairs.
* The sharper test (3) uses additionally at most four roots per
  endpoint. If $n_{++}(Y)=0$ then **every** such arc has to satisfy
  the exact transport equality in (3).
* For a proper height $T$ on the finite first markings, the
  signed cut count $J(c)$ of §4 satisfies
  $$
             \operatorname{Var}_{-\infty<c<+\infty} J(c)=2n_{++}(Y).
                                                                    \tag{1}
  $$
  Each regular cut requires only finitely many single-mark data.
  A nonzero cut suffices. The first and last levels are both zero.
  This is one reason the total signed count over the whole curve
  can miss every true pair.

There is no assumed properness of raw inverses, no bound at infinity
on the weak solution surface, and no assumption that a particular
first marking works. The [calculation at the logarithmic ends](LOG-END-FLUX.md) gives
an imbalance on the two nonzero levels, one for each sign of $h$.
The integer tests do not yet prove that some
cut has to be nonzero for every general real target.

## 1. A quartic on each end fiber

Write $m$ for a real first mark of position $\ell$ and let
$\lambda$ be the trial position. Put $w=(a,b)$ and use the data
$p,X,Y_*,R_1$ from REAL-MARK-WINDING (1). At a finite first mark set
$$
    x=\frac{X}{\lambda-\ell},\qquad
    y=\frac{Y_*+(1+\lambda^2)R_1}{\lambda-\ell}.
$$
Here $x$ has degree at most four and $y$ at most six. Use their
homogeneous forms at infinity, of degrees four and six respectively,
or divide the associated homogeneous forms by the line of the first
mark if that mark itself is infinite. A change of trivialization
preserves the local signs below. We use the projective angle of
$((1+\lambda^2)x,y)$, with positive direction given by increasing
angle in the ordinary oriented plane. The factor $1+\lambda^2$
causes no real zeros.

For an ordinary cut end define
$$
       E(m)=-\sum_{\substack{x(\lambda)=0,\ \lambda\ {\rm real}\\
                            p(\lambda)>0}}
                       \operatorname{sgn}(x'(\lambda)y(\lambda)).
                                                                    \tag{2}
$$
Ordinary means the displayed roots are simple, the leading quartic
coefficient is nonzero, the marking is finite, and there is no
common zero of $x$ with $p$ or with $y$ at an allowed position.
The sum is the signed number of crossings of $[0:1]$ on the
allowed fiber, not the number of factorizations. Its absolute value
is at most four. When $p>0$ on the projective line the sum is even.
A closed arc can be cut at an ordinary point or used without endpoints.

For the genericity used here, work on the full first-mark incidence.
The pencil six-vector at relative position $t=\lambda-\ell$ is
$q(Z)+tL+t^2q(r)$ with $L$ arbitrary by freedom of $N$.
For instance set $k=(2,-1),h=3$, $Z=(1,-2,3,1)$,
$r=(1,3,2,-2)$ and $L=q(1,2,1,-3)-q(Z)-q(r)$.
The quartic at $\ell=0$ has degree four, is square-free and
coprime to $p$, checked in the script. Thus exceptional quartic
shapes occur at most finitely often over a general $Y$, since the
first-mark total space is irreducible of dimension 44 over the
43-dimensional target. A proper lower-dimensional subset need
not meet a general fiber at all. The same dimension argument
applies below, using generic smoothness in characteristic zero.
In particular we do not require the projection to be immersive
at every point with a repeated quartic root.

## 2. Three trial events and the primary event

On the product of an oriented compact arc with the position circle
write $s$ for a local increasing coordinate along the arc. Restrict
to $p\ge0$. Count the following events once each with signs. All
occur at finite trial positions. Keep the first and trial positions
distinct in the first line.

| Event | Condition for inclusion | Contribution |
|---|---|---|
| Trial | $p=0$ and $a=0$, $b=0$ or $\Delta=0$ | $\operatorname{sgn}((p_s x_\lambda-p_\lambda x_s)y)$ |
| Primary | $p(\ell)=0$, so $\lambda=\ell$ | $\operatorname{sgn}(p'(\ell) A_s C D (vC-uD)/h)$ |

In the trial row $p=0$ is required in all three cases.
Here $\Delta=va-ub$ and $Z=(A,B,C,D)$ is the first ordered
difference, taken in either local order. These are the signed events
whose sum is denoted by $b$ on an arc, distinct from the letter
$b$ in $w$. The orientation of the boundary of $p\ge0$ follows
the vector $(p_\lambda,-p_s)$ in $(s,\lambda)$. Thus at a zero
of the first entry its crossing sign at $[0:1]$ is exactly
the sign in the first row. At $p=0$ away from the primary,
$X=ab\Delta/(2h)$ and the excluded second-entry zeros are absent
by REAL-MARK-WINDING §2. Each of these three trial events is
transverse over a general target. At a distinct candidate the
six-vector is free, giving the two independent equations $p=0$
and one simple factor of $ab\Delta=0$. Intersections of the
factors, or the vanishing of both $u,v$, are absent by dimension.
A trial event with an infinite primary mark is absent by the
additional codimension of an infinite first position.

For the primary contribution use a moving trial coordinate
$t=\lambda-\ell(s)$. Its use does not change the determinant
in the table. At $A=t=0$ one has
$$
 \begin{aligned}
    p_s&=0,\quad p_t=p'(\ell)\ne0,\quad x=0,\\
    y&=4(1+\ell^2)p_t B^2(vC-uD)^2,\\
    p_s x_t-p_t x_s&=4p_t^2 A_s C D(vC-uD)/h .
 \end{aligned}
$$
Indeed $p(s,0)=A^2$, $w(s,0)=2A(C,D)$ and
$vc-ud=2B(vC-uD)$ at the primary. On $p=0$ we have
$t=-A^2/p_t+O(A^3)$ locally, giving the last formula by
$X=ab\Delta/(2h)$. All the nonzero conditions follow on the
ordinary part of $A=0$, which is smooth and has at most finitely
many points over a general target. In particular $A_s\ne0$ by
generic smoothness or the divisor is absent. Changing the order
of inputs negates all four entries of $Z$ and leaves the sign
unchanged. **Even when there is another real factorization of
this position**, this is an event of the second row. Its
contribution belongs to the boundary. It is never a true second
position.

## 3. Transport and a bound independent of endpoint root isolation

Let $C$ be the oriented arc from $m_0$ to $m_1$. With $\iota(m)$
the local sign of a true pair as seen from its mark $m$, one has
$$
         E(m_1)-E(m_0)+b(C)=2\sum_{m\in C}\iota(m).                \tag{3}
$$
Only marks with a genuine second position are summed. On a closed
component omit the two end terms. This is the boundary degree
theorem of REAL-MARK-WINDING. Specifically, the two end fibers
carry opposite induced orientations. The vertical direction of the
projective target has only the preimages in §1 on those fibers and
the events of §2 on the rest of the boundary. It misses the corners
and is a regular value on each open face. This proves (3) even
if the allowed part of the position circle changes topology
inside the arc. The right hand side counts opposite signs at the
two marks of any one true pair. In particular at least
$$
       \tfrac12|E(m_1)-E(m_0)+b(C)|
$$
distinct unlabelled inverses have **exactly one** mark in $C$.
Taking the worst endpoint bound gives the first assertion.
Equivalently on a curve without true pairs the running sums of
the signed boundary events have oscillation at most eight. These
are signed sums, not a bound on the unsigned number of events.

Formula (2) needs no angular integration. In the four-dimensional
real algebra $\mathbb R[\lambda]/(x)$, let $S(g)$ be the signature
of the trace form with weight $g$. A real simple root contributes
$\operatorname{sgn}g$ and a simple conjugate pair contributes
zero, since on $\mathbb C$ a nonzero weighted trace pairing has
one positive and one negative direction. Thus
$$
               E=-\tfrac12(S(x'y)+S(px'y)).
$$
This discards the entire side $p<0$ even when it has a candidate
square over the complex numbers.

## 4. A proper real cut and the exact variation

On the finite part of the first-mark curve take
$$
    T(m)=1+h^{-2}+\|\text{weak coordinates}\|^2+
                   \|Z\|^2+\ell^2+\gamma\ell .
$$
Use all the real affine coordinates of the weak chart of
[MARKED-CURVE §1](MARKED-CURVE.md). The norm of the difference
does not depend on its sign. Every sublevel is compact. Indeed
$T$ bounds all the coordinates, keeps $h$ away from zero and
prevents the first position from moving to infinity. The defining
polynomial equations on that bounded set are closed, and zero
difference is absent at the given general target even at a
limit. The unordered quotient is by a finite group.

Choose $\gamma$ general. No two of the finitely many true marks
have the same height. One way to see this without choosing a
target-specific separating coordinate is to use
[the full ordered group](TERMINAL-MONODROMY-44.md). The two
distinct position values of one unlabelled inverse can be
interchanged while every ordered sheet of another is fixed.
An identity of a position across those two inverses would then
identify both positions in the first, a contradiction. Hence all
the true positions are pairwise distinct generically. An
alternative avoiding that group theorem is to add to $T$ a
general small linear combination of **all** the weak coordinates
and $\ell$. Different true marks are distinguished already by
these coordinates, including the two at one weak point. These
extra linear terms preserve properness. One may even choose a
general height function once on the total incidence and exclude a
proper algebraic subset of targets, by the same finite-fiber
separation argument. No continuous choice of inverse is involved.

For a regular level $c$ with ordinary end fibers, let $b_c$ be
the sum of §2 over $T<c$ and put
$$
       J(c)=\tfrac12\left(b_c+
              \sum_{T(m)=c}\operatorname{sgn}(T_s(m))\,E(m)\right). \tag{4}
$$
Semialgebraicity, compactness and the genericity checks give
only finitely many events and levels to exclude. Equation (3)
on the components of the sublevel gives
$$
                J(c)=\sum_{T(m)<c}\iota(m).
$$
Each true pair enters at two separate levels with opposite
signs. None is lost at infinity by MARKED-CURVE §3. Thus as
the level increases each of the $2n_{++}$ entries causes one
unit jump, and nothing else causes a jump. This proves (1), using
the variation on the allowed regular levels, or equivalently the
variation of the right-continuous extension. It remains valid
when the marking curve has noncompact ends or when a compact
component has an even number of self-intersections. In particular
an upper gap would force (4) to vanish for **every** regular cut
of every general target in the gap.

## 5. Verification and scope

[The exact check](check_mark_cuts.py) verifies the recovery and
primary determinant identities and computes the signed quartic
levels by rational congruence. It tests genuine and conjugate
second positions and all four sorts of boundary events. The
primary event in the check has a second real factorization at
the same position. Its contribution to (3) after the correction
is zero. [Replay](mark-cuts-replay.txt) uses Python with SymPy.

The sign paths in that check are examples of unrestricted pencil
data. They validate the formulas. No claim of global target
coverage rests on them. Equations (1) and (4) also do not bound
the complexity of constructing a whole single-mark curve.
A proof of positive variation on every general target, or one
such target proved to have zero variation on a stable open set,
is still needed for the [seven-gate typical cost](TYPICAL-COST.md).
