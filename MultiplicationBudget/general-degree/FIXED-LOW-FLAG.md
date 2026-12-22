# All initial slopes at fixed upper data, on a connected real family

Write a monic centered degree-56 target as $N$. In this note
only the 34 entries
$$
                         N_{54},\ldots,N_{21}                       \tag{1}
$$
are initially prescribed. Work with the real products of
[FREE-SEVEN-INVERSE](FREE-SEVEN-INVERSE.md) and the
first-five-space limits of [FREE-SEVEN-56](FREE-SEVEN-56.md).
For a monic Laurent expansion at infinity put
$$
       T=[N^{1/4}]_+,\qquad B=[\sqrt N]_+-T^2 .
$$
In particular $B_{13}$ is known from (1). The coordinates
to prescribe on the third space are
$$
 Q_*=X^4+t_*X^3,\qquad L_*=X^5+u_*X^3,\qquad
                   (t_*,u_*)\in\mathbb R^2 .                       \tag{2}
$$

**Theorem.** There is no restriction on the two real entries
in (2) at fixed (1) for the common center. The following
statements also hold.

* The center can be chosen with fourth direction
  $H_*=X^7+a_*X^6+b_*X^3$. For $B_{13}\ne0$ take **any**
  $a_*$ of strict opposite sign. For $B_{13}=0$ take
  $a_*=0$. In each case one may prescribe any sufficiently
  large positive $b_*$, with all the entries (1) still exact.
  There are two solutions of the construction with opposite
  signs of an auxiliary fifth coefficient.
* At $B_{13}\ne0$ genuine programs of history **56** realize
  (1) with *every* (2) exactly. The earlier flag over (1)
  has a continuous section over the entire real slope plane,
  in particular in a single connected family of programs.
  One may simultaneously prescribe any values at
  $14,7,5,4,2,1,0$. When $u_*\ne0$ one can replace 5 by 3
  in this list. At arbitrary (1) the assertion for 56 holds
  in joint closure by approximation of (1).
* For **all** (1), including $B_{13}=0$, the analogous
  assertion holds for genuine programs of history **49**
  with the third direction $L_*+\epsilon X^6$ for either
  sign of sufficiently small nonzero $\epsilon$. One need
  not perturb a single one of (1). This gives the prescribed
  third space in closure at the exact upper data.

These positive projection statements use true middle products
and the exact last degree. For example, any proposed
certificate of failure depending only on (1) and absence of a
given initial real slope pair in 56 is impossible on the
generic part of (1). A missing *full* output can still have
correlated restrictions involving the remaining rows.
After fixing the seven extra readouts in the first list
there remain fourteen rows to match simultaneously,
$20,\ldots,15$, $13,\ldots,8$, 6 and 3. We do not infer
coverage of any full low plane with the other rows fixed.

## 1. A translated calculation and two arbitrary positive scales

Translate first. Let $r=t_*/4$ and use the upper data of
$N(X-r)$. Use $T,B,C$ of FREE-SEVEN-INVERSE §1 in that variable.
Taking the polynomial part commutes with translation, so
$\tau=T_{13}=-14r$ and $B_{13}$ is unchanged. Work with
$Q=X^4$ and $L=X^5+uX^3$, taking $u=u_*+10r^2$. Upon
undoing translation one gets (2) after eliminating the quartic
from the five and using $\Pi_2$.

Take real $\omega\ne0,\ K>0$ and now put
$k=4\omega^2+K/2$. To check the extra freedom in $k$, replace
the two products in FREE-SEVEN-INVERSE by
$$
         P_1=(T+\omega R)^2-(U+3Z/8)^2,\qquad
         P_2=(T+4\omega R)^2-(2U-3Z/4)^2 .
$$
Their mean $(4P_1-P_2)/3$ is
$T^2-4\omega^2 R^2-2UZ$. Put
$$
 \begin{aligned}
  J&=(P_2-P_1)/(6\omega)
             -(5\omega/2-1/(2\omega))T+v_0=TR+D,\\
  D&=\tfrac52\omega R^2+
       (-U^2/2+5UZ/8-9Z^2/128)/\omega
                       -(5\omega/2-1/(2\omega))T+v_0,\\
  M&=T^2+B+KR^2/2+K\Xi-K^2/8,\qquad \Xi=[RD/T]_+ .
 \end{aligned}
$$
Here $v_0\in V_4$ and $D$ has degree at most 13. Form the
last product $M^2-KJ^2$. For $M$ to be in the readout space
it suffices that
$$
            F=B+k(R^2-T)+2UZ+K\Xi\in V_4 .                         \tag{3}
$$
The difference from $(T^2+B)^2$ is
$$
  -2KT(RD-T\Xi)+(M-T^2)^2-B^2-KD^2-K^2T^2/4 .
$$
It has degree at most 27. The argument uses only monicity
of $T$ here. The seven further matching equations are the
rows $13,\ldots,7$ after division by $2T$ and subtraction
of $C$.

## 2. A free large parameter with both directions prescribed

Use (4)–(7) of FREE-SEVEN-INVERSE, keeping the letters there.
Replace the factor on $\Xi$ in $F_0$ by $K$. Put
$$
    \eta=2a-\tau=-B_{13}/k,\qquad
    2z=-B_{12}-k(a^2+2v-T_{12}),\qquad
    2kw=-B_{11}-4az-2kav+kT_{11}.
$$
For $\eta\ne0$ take $\rho=\sigma=0$. For $\eta=0$ take
fixed real $\rho,\sigma$ with
$$
      B_{12}+2k\rho\ne0,\qquad
      \sigma-a\rho-(B_{11}-2aB_{12})/k\ne0 .                        \tag{4}
$$
Keep $u$ fixed and let $v$ tend to either signed infinity.
The row ten equation now determines $c$ exactly by
$$
           2kc=-B_{10}-k(2aw+v^2-T_{10})
                               -2z(u+v+\rho+a^2).
$$
Rows nine and eight determine $h_0,j_0$ as before. The
large terms are
$$
 \begin{aligned}
 z&=-kv+O(1),& w&=av+O(1),& c&=v^2/2+O(|v|),\\
 h_0&=kav^2/2+O(|v|),& j_0&=O(v^2),&
 e&=v^3/2+O(v^2).
 \end{aligned}                                                       \tag{5}
$$
Indeed in row nine the quadratic terms before $2h_0$ are
$2k(ac+vw)+2z(av+w)$ up to $O(|v|)$. In row eight the
only possible cubic terms sum to $2c(kv+z)$, of order at
most two. Finally $e=(j_0-z(u^2+b))/k$ with $b=c-uv$.

The fifth-space correction $X^2 Z=zH+zuL+hQ$ still holds.
The top data in $D$ and $R$ needed for $\Xi_6,\ldots,\Xi_3$
again ignore $d,e,p,q$. In particular $\Xi_6=O(1)$ and
$\Xi_3=O(v^2)$, as seen by division at degrees 20 through
17. For $F_0$ one has
$$
       (F_0)_6=kv^4/4+O(|v|^3),\qquad
       (F_0)_7=O(|v|^3),\qquad G_*=O(|v|^5).
$$
The only fourth-order term in row six is $kc^2$. In
particular $q_*=v^3/8+O(v^2)$. In the equation for $d$
after substituting for $q$ in (7) of FREE-SEVEN-INVERSE,
the quadratic, linear and constant coefficients are
$$
 O(1/|v|),\qquad 3kv^3/8+O(v^2),\qquad O(|v|^5).
$$
Hence there is a simple solution $d=O(v^2)$ and
$q=v^3/8+O(v^2)$. For instance substitute $d=v^2 d'$,
divide by $v^5$ and solve near $1/v=0$. The coefficients
are rational in $v$, with the indicated removable limits.
The displayed linear pivot proves regularity also for
nearby varying data. The mean equations leave $p,v_0$
free as before.

## 3. Seven more rows with a free large fifth coefficient

As in FREE-SEVEN-INVERSE §3 the direction of $p$ now gives
the special column $(K/\omega)P_*$ on the first four of the
seven rows, where
$$
                     P_*=(R(V+qX)X^2\bmod T).
$$
Indeed absorb the old change
$(p^2 X^4/2-5p X^2Z/8)/\omega$ in $v_0$. What remains in $D$
depends linearly on $p$ with coefficient $-(V+qX)X^2/\omega$.
The other three columns are $-K$ times $R^2-T,RL,RQ$ on
these rows. For the last three rows $9,8,7$ the columns
from the three free lowest entries of $v_0$ are triangular
with diagonal $-K$.

Use $L_0(Y)=Y_{10}-aY_{11}+(a^2-v-u)Y_{12}$. The columns
$RL,RQ$ have rows 12 and 11 as successive pivots, zero in
row 13, and are killed by $L_0$. The old column satisfies
$$
 kL_0(R^2-T)=-B_{10}+aB_{11}-(a^2-v-u)B_{12}-2\rho z .             \tag{6}
$$
This follows from the first four equations of (3).
In computing $P_*$ subtract the product of $T$ with
$$
              X^2+\eta X+a^2+2v+\rho-T_{12}-\tau\eta .
$$
If $\eta=0$ its thirteenth row after reduction is
$\sigma-a\rho-(B_{11}-2aB_{12})/k$. Equations (4) and
(6) prove the rank claim in this case.

If $\eta\ne0$ we have
$$
 (P_*)_{13}=O(|v|),\qquad (P_*)_{12}=2v^2+O(|v|),\qquad
 (P_*)_{10}-a(P_*)_{11}=13v^3/8+O(v^2) .
$$
Indeed the last leading sum is $e+q+2vc$, and the division
correction there is at most linear. Therefore
$$
 L_0(P_*)-(P_*)_{13}L_0(R^2-T)/\eta
                          =-3v^3/8+O(v^2)\ne0
$$
for $|v|$ large. This proves the four-column claim, so the
mean and the last seven solves continue regularly. The input
pair $(t_*,u_*)$ was held fixed throughout. In particular
the upper rank is still 34 with those coordinates fixed.

Undo translation. Then $a_*=a+7r=-B_{13}/(2k)$. Every
positive $k$ is possible, for example by $K=k$ and
$\omega=\sqrt{k/8}$. For fixed $k,r,u$ the translation
and reduction of $H$ change $b=c-uv$ by a constant
independent of $v$. Thus $b_*=v^2/2+O(|v|)$. The two tails
give the claimed two choices for any sufficiently large
$b_*$. Even the derivative on each tail is $v+O(1)$,
since here $c$ is a polynomial of degree two in $v$.

## 4. True programs and a connected family

The two true positions have difference with nonzero top
entry at 21, and the two final factors differ there as
well. In particular the rank 34 right inverse on the common
center can be followed in true product coordinates on
either approach below. Reduce $T$ by its old space, recording
the coefficients being removed. Use the five-product
construction on the reduced representative and restore
these coefficients on the moving space. Keep every other
operand shift and readout in its moving basis. The resulting
map to (1) is real analytic at the effective limit and retains
its upper rank. Concretely one can feed the inverse just
constructed a variable list of 34 upper entries. At zero
approach parameter the resulting output on (1) is the
identity in that list. The implicit function theorem now
adjusts just that list for sufficiently small approach
parameter to keep (1) exact.

In 49 use FREE-SEVEN-56 §1 with either sign of the small
parameter, keeping $Q_*,L_*+\epsilon X^6$ fixed during the
solve. In 56 use §2 of that note, keeping both elements
of (2) fixed. The latter works for $a_*\ne0$. Base cases
with $B_{13}=0$ are limits in the projected coefficients by
perturbing $B_{13}$. In 49 one can take the limit while
keeping the projection fixed even in this case.
On the two approaches the available fourteen, the
effective fourth element with nonzero row seven, the
effective third element, the quartic and $\Pi_2$ give
the seven extra readouts stated above. They act after
all upper matches are made.

To verify connectedness in 56, fix (1) with $B_{13}\ne0$
and fix $k,K,\omega$. Use $\rho=\sigma=0$ and the positive
$v$ tail. Over each compact disk of slope pairs the bounds
and solves in §§1–3 work for every $v$ above some uniform
threshold, with a single analytic choice given by the
formulas. In particular (7) of FREE-SEVEN-INVERSE is
linear here. Choose a continuous $v(t_*,u_*)$ exceeding
these thresholds, for instance by interpolating a strictly
increasing sequence of upper bounds at integer radii, each
one taken on the next larger disk. The adjusted high solve
and the scalar solves on the 56 approach have unique germs
at parameter zero for those data. On a compact disk these
germs give a single continuous choice for sufficiently small
positive reciprocal size. Indeed a finite cover suffices,
and the local solutions agree on overlaps near zero by
local uniqueness. Equivalently the solution near zero of
the perturbed identity above is the unique fixed point of
a uniform contraction on a small closed ball about the
specified upper data. The quadratic roots in the fourth
product can be ordered by size on the strict side of the
guard. Choose a positive continuous reciprocal size
sufficiently small on successive disks by the same radial
interpolation, using lower bounds on the allowed radii.
This gives the section and proves the connectedness claim.
No uniform parameter bound as the slope pair diverges is
asserted.

[The exact checks](free_seven_inverse.py) include nonzero
translations, vanishing and nonvanishing $B_{13}$, a prescribed
centered $u_*=0$, and a change of both scales. The calculations
rebuild the two real products and their last product over the
rationals or a quadratic extension. See [the replay](free-seven-inverse-replay.txt).
The passage to genuine histories uses the analytic argument in
§4, independently of these sample checks.
