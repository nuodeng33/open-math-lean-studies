# An exact interval across three budgets at a common real prefix

Work with centered monic real targets $Z,Y,N$ of degrees $32,44,56$.
Write “through $i$” for all coefficients from the leading term
down to $X^i$, including both endpoints. The specific sharing in this
note is as follows.

* Take the true seven-product history at 44. Its first four products
  supply $V=\langle 1,X,X^2,X^4,H,T\rangle$ with $T=HL$. Products
  five and six give two different marked positions on a common
  pencil. Use one of these, computed first, for a six-product C
  output, on a separate last multiplication.
* For eight products keep the entire seven-product space and extend
  by history 39, multiplying a monic degree-44 element by a degree-12
  element of $V$. The former may differ from the seven-product output
  by any of the first six products and old readouts.

Thus we keep real registers, including the two factorizations. We
do not merely require the three degree lists. All prescriptions refer
to the **same** $X$, without translating one target separately.

**Results.** Subject to the logarithmic head identities below and
$h\ne0$, any two prescriptions $Z$ through 19 and $Y$ through 18
are simultaneously attainable in this sense. The old readouts
at $12,8,4,2,1,0$ on either output may also be prescribed. A third
prescription $N$ through 48 is possible at the same time off one
explicit hyperplane $A=0$ from (7). Still assuming $A\ne0$, there
is an exact change at the next coefficient $N_{47}$.

* Given the compatible higher data, allowing $N_{47}$ to vary gives
  all real $Z_{19}$, even if $N_{47}$ is restricted to either
  sufficiently distant tail depending on $Z_{19}$.
* Fixing $N_{47}$ confines $Z_{19}$ to a **bounded interval**.
  When the interval has positive length, the entire interval is
  attained in the closure of this simultaneous projection with
  every other prescribed coordinate fixed. Its exterior is missed
  even allowing unbounded register weights. The interval may be
  empty. Its endpoints follow from two explicit quadratic tests.

The same test works through $N_{37}$ by checking the extra linear
product identities. Section 5 specifies the quantifiers at a
singleton and at singular guards. The occurrence of a genuine
interval in place of the real line is a restriction on **joint**
coverage. It does not give an open hole for any individual budget.

## 1. Head coordinates

For a centered monic polynomial $P$ of degree $m$ use
$$
 [P]=(P_{m-2},P_{m-3},P_{m-5}-P_{m-2}P_{m-3}) .
$$
These entries of the formal logarithm of the normalized reversal
add under products. We need
$$
 \begin{aligned}
 [Z]&=3[H]+2[L],&[Y]&=4[H]+3[L],&[N]&=5[H]+4[L],\\
 [L]&=3[Y]-4[Z],&[H]&=3[Z]-2[Y],&[N]&=2[Y]-[Z].                 \tag{1}
 \end{aligned}
$$
The last condition is used only if the upper target is prescribed.
For $L=X^4+dX^2+eX$ the third entry must be $-de$.
The octic has the form
$H=X^8+uX^6+vX^5+b_4X^4+wX^3+b_2X^2+b_1X$.
The triple fixes $u,v,w$. Set
$h=\mathrm{res}(H/L)=w-ue-vd+2de\ne0$. Here residues take
the coefficient of $X^{-1}$ and polynomial parts are denoted by
$[\,]_+$. Necessity of (1) follows by multiplying the indicated
heads. Corrections first entering four rows down are centered
there and preserve the three entries.

Use [HIGH-PAIR-44 §§1–6](HIGH-PAIR-44.md). Thus $F,G\in V^2$
are the centered monic factors of degrees 24 and 20 with
$Y=FG$ through 18. The superscript on $V$ denotes linear span
of products. Write $\mathcal W=V+\langle F,G\rangle$.
Modulo $V$, $F+\ell_iG$ are the two real products of pairs
of degree 12. We may use either as the first one. With
$J=F/G$, set
$$
  A=J_{-2},\quad B=J_{-3},\quad
  r=\frac{J_{-5}+(u-d)B+(v-e)A}{h},\quad
  \tau=4\,\mathrm{res}((Y/L^3)^{1/4})/h .
$$
In this notation $A,B,r$ encode the three remaining octic
coefficients. The fourth free parameter $a_0$ fixes
$$
 n_1=(\tau-a_0)/3,\qquad a=(2\tau+a_0)/3,\qquad
 p(\ell)=(\ell+a_0)^2+\delta,\qquad
 -\delta/4=\xi+a_0^2/3-3r^2/8+3AB/(4h),                           \tag{2}
$$
where $\xi$ is the fourth-root expression in HIGH-PAIR-44 (19).
Equations through row 18 are sufficient for these identities,
by their Laurent orders. In particular $F=[Y/G]_+$.
A real marking requires $p(\ell_i)\ge0$.

## 2. Keeping three more choices free at 44

For any fixed such head with $A\delta\ne0$, any two positions
$\ell_1\ne\ell_2$ with $p(\ell_i)>0$, and **any** values of
$t,x_2,x_3$ in HIGH-PAIR-44 (1)–(3), we can match $Y$ through 18.
This order of choice is essential. Solving for $x_3$ by the earlier
bilinear method would use up one of the two coordinates needed
at degree 32.

Indeed take the positive square roots $A_i$ and in that note's
(3)–(5) set
$$
                  B_1=M,\qquad B_2=-M+z,\qquad -1\le z\le1 .
$$
Here $M$ is large and positive. The two differences in (4)
solve for $y_2,y_3$ with common denominator, up to a constant,
$$
             \ell_2-\ell_1-M(1/A_1+1/A_2)+z/A_2 .
$$
It has size comparable to $M$ throughout the interval. The
numerators are $O(M)$ since $B_2^2-B_1^2=-2Mz+z^2$. So the
$y_j$, both $C_{ij}$ and $n_6$ stay bounded. The difference
of the sixth equations after subtraction of their right sides
is now
$$
                    h(-2Mz+z^2)+O(1).
$$
The constant is uniform in $z$. There is a real zero by continuity.
The old shifts in §3 of that note finish the match through 18
since $j=-h\delta/4$ and $A$ are nonzero. All operands are real
and finite. In particular solving for the two positions requires
no root of an uncontrolled many-variable eliminant here. Clearing
the squared common denominator gives a polynomial of degree at
most four in $z$. A strict sign bracket with nonzero denominator
can be obtained by doubling $M$.

## 3. Reading the six-product mark without knowing the factors

Compute the two numbers
$$
 \theta=\mathrm{res}(Z/T^2)/h,\qquad M_Z=\mathrm{res}(Z/(HT))/h .
$$
A matching C output through row 19 forces the position of its
marked product and its first square coordinate:
$$
          \ell_1=\theta-a,\qquad
          M_Z=m_1+\ell_1n_1,\qquad
          p(\ell_1)=\theta^2-4M_Z .                               \tag{3}
$$
To check this write $P_1=F+\ell_1G$ modulo $V$. It has the form
$$
 P_1=T^2+(a+\ell_1)TH+T f+
       (m_1+\ell_1n_1)H^2+\text{terms of degree at most ten},
       \qquad f\in\langle L,X^2,X\rangle .
$$
The output is $(P_1+v_1)D_1+v_2$, with $v_1,v_2\in V$ and
$D_1\in H+\langle X^4,X^2,X,1\rangle$. In division by $T^2$
only the $TH$ term contributes a residue, since
$\mathrm{res}(D_1/L)=h$. On division by $HT$ only $H^2$ does:
$fD_1/H-f$ has degree at most zero with no residue. The correction
$v_1D_1$ has degree at most 20 with zero slot 19. This proves the
first two identities. The third is the square test.

Conversely suppose (3) holds with $p(\ell_1)>0$ and $A\delta\ne0$.
Take any other position with positive $p$. Fix $t$ arbitrarily.
At $x_2=x_3=0$ use $G_*=TR+n_1H^2+tT$ as in HIGH-PAIR-44
and the reference
$$
         P_*=[Y/G_*]_++\ell_1G_*,\qquad D_1=[Z/P_*]_+ .
$$
The logarithmic conditions give $[D_1]=[H]$ since the quotient
starts at degree eight. Hence $D_1-H\in\langle X^4,X^2,X,1\rangle$.
The remainder has degree at most 22 by the first residue in (3).
Indeed in $Z/P_*$ the correction to $Z/T^2$ at the residue is
$-(a+\ell_1)h$; the relative order-eight terms miss order nine.
All later choices of $x_2,x_3$ and the other pencil data change
$P_*$ in degree at most 14, so this quotient does not change.
The two variables enter its degree-14 and degree-13 coefficients
with diagonal $-1$ and zero off-diagonal by HIGH-PAIR-44 (2).
Thus take
$$
               x_2=-(Z-P_*D_1)_{22},\quad
               x_3=-(Z-P_*D_1)_{21}.
$$
Use §2 above to construct the true products, then change the
coefficient of $T$ in $v_1$ to match row 20. The second residue
in (3) now forces row 19 since the remaining difference has
degree at most 19 and $HT$ is monic of degree 20.
This proves sufficiency with actual shared first five products.

## 4. The interval and the free fourth coordinate

By (2), (3) is equivalent to the equality
$$
   M_Z=\xi-\frac{3r^2}8+\frac{3AB}{4h}
                +\frac{a_0^2}3+\theta n_1-n_1^2 .
$$
Its right side is
$$
  M_{\min}+\frac29\left(a_0+\frac{2\tau-3\theta}{4}\right)^2,\qquad
  M_{\min}=\xi-\frac{3r^2}8+\frac{3AB}{4h}
          +\frac{\theta\tau}3-\frac{\tau^2}9-\frac{(2\tau-3\theta)^2}{72}.
                                                                    \tag{4}
$$
Thus the exact necessary interval is
$$
                         M_{\min}\le M_Z\le\theta^2/4 .           \tag{5}
$$
Every point with $M_Z<\theta^2/4$ admitting a root of (4)
with $\delta\ne0$ is sufficient if $A\ne0$. When only $Z_{19}$
varies, $\theta$ stays fixed and $M_Z$ has slope $1/h$. Excluding
$\delta=0$ removes at most two values of $M_Z$, by (2).
For $A\ne0$ and positive interval length, this proves equality
with the interval **after closure**, even if only $Z_{19}$ varies.

For $Z,Y$ alone, $A\ne0$ and $B$ may be chosen arbitrarily.
As $|r|$ grows, keeping them fixed, the two tests in (5) always
become strict. In fact
$$
          \theta\text{ is constant},\qquad M_Z=-3r^2/16+O(|r|+1).
$$
To see the first assertion put $C=(Z/L^2)^{1/3}$, with the formal
monic branch. Then $C-H$ has degree at most four with no cubic
term. In $Z/T^2=C^3/H^2$ the squared and cubed corrections have
zero residue, so $\theta=3\,\mathrm{res}(C)/h$.
In $Z/(HT)=LC^3/H^2$ the first terms are $HL+3L(C-H)$.
The cubic term $L(C-H)^3/H^2$ again has no residue. For the
quadratic term use $H=H|_{r=0}-r\psi/4$ from (20) of HIGH-PAIR-44.
The residue of $L(C-H)^2/H$ is unchanged on using the denominator
$C$ since the change has no residue for the same reason.
Finally $\mathrm{res}(L\psi^2/C)=-h$: in drops two, three and
five, $\psi/C$ agrees with $1/L$ except for the extra $-h$ at
drop five. Thus $L\psi^2/C$ has the residue of $C/L$ minus $2h$.
This proves the estimate. Now (4) gives
$a_0^2\sim27r^2/32$ on either root, and (2) gives
$\delta\sim 3r^2/8>0$. The two real marks of §3 are available.

## 5. Which upper coefficient forces the interval

Let $D=[N/Y]_+$, and assume (1). Put $\bar H=H|_{A=B=r=0}$
for the canonical octic given by HIGH-PAIR-44 (20), and
$j_0=(D-\bar H L)_8$. Define
$$
          (c_6,c_5,c_3)=(D-\bar H L-j_0\bar H)_{6,5,3}.
$$
If the degree-44 output and the eight-product continuation use
the same seven-product space, necessarily
$$
               \deg(N-DY)\le36,\qquad D\in T+\langle H,X^4,X^2,X,1\rangle
                                                                    \tag{6}
$$
for matching through row 37. In fact the difference from the
degree-44 output in the last multiplication has degree at most 24,
and that output differs from $Y$ only in degree at most 17. The
last readout on degree 44 can be absorbed into the constant of $D$.
Conversely (6) suffices for the upper prescription as soon as the
lower two have been matched. Just multiply the actual degree-44
output by $D$.

The three scalar equations for membership in (6) are
$$
                  (4c_6,4c_5,4c_3)=(A,B,eA+dB+hr).               \tag{7}
$$
Indeed $H=\bar H+(\Theta-r\psi)/4$ with the notation of HIGH-PAIR-44.
The required coefficient on $H$ after $T$ is $j_0+r/4$.
Substituting and reading $6,5,3$ yields (7). All higher entries
are already accounted for by (1) and the octic coefficient.
Slots $4,2,1,0$ are free.

For a prescription only through 48, $D$ is determined through
degree four, so only $A,B$ are fixed. The construction at large
$|r|$ applies as long as $A\ne0$. At 47 the third coordinate in
(7) fixes $r$ uniquely with slope $4/h$ in $N_{47}$. Thus the
unbounded tails in §4 translate into both tails of $N_{47}$.
For a prescription through 37 check (6) as well. For each fixed
admissible $Y,N$ the interval in §4 is necessary; the quantities
in (1)–(7) are continuous wherever $h\ne0$. Even if all prescribed
coordinates vary in taking the joint closure, points strictly
outside the interval cannot enter by divergent programs with
these same sharing requirements. The lower bound and the upper
bound both matter. For fixed $Y,Z$ except $Z_{19}$, and fixed
$A\ne0,B$, taking $|r|$ large gives a nonempty finite interval,
so each exterior contains an open set relative to the compatible
data. At a singleton the two inequalities alone do not establish
attainability. At $h=0$ this reduction makes no claim.

The [secant argument](JOINT-Z16-Y18.md) extends the simultaneous
projection through $Z_{16}$ on a general compatible lower slice.
For instance, fix any $Y,L$ with $h\ne0$ as above and, optionally,
a compatible $N$ through 48 with $A\ne0$. The closure of the
attainable $Z$ projections through 16 is the **entire** slice
$[Z]=3[H]+2[L]$ with these other prescriptions held fixed.
Indeed use the large-$|r|$ construction for the given $Z$, then
approximate it by general $Z'$ in the smaller affine fiber fixing
both residues in (3). Use the same $r,A,B,a_0,\ell_1$ and that
secant argument. Through row 48 the upper prescription is unaffected.
By semialgebraicity this also gives exact simultaneous solutions
for general $Z$ in the larger slice. At fixed eligible $N$ through
37 the same approximation works on every successful open interval
described above, including the endpoints by passage to closure.

The theorem concerns sharing a product and then a space. It does
not require or imply that separate solutions of three prescribed
targets have to share them. In particular it cannot be used to
negate or prove local convexity of the original real boundary.

Run `python -B shared_interval.py` with SymPy for
[the exact checks](shared_interval.py) and [replay](shared-interval-replay.txt).
They verify the two extracted residues, the two coefficient
corrections, the rank-three relation (7), the quadratic coefficient
in $r$, and a sign bracket with nonvanishing denominator in §2.
