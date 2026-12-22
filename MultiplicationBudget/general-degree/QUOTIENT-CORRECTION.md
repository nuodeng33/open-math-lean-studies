# One free quotient coefficient and the sharp count for prescribed divisors

Use the history 39 notation of [CUBIC-LINE](CUBIC-LINE.md) and [RESIDUE-SCALAR](RESIDUE-SCALAR.md).
All coefficients below are ordinary coefficients. Let $N$ be
any real centered monic polynomial of degree 56. For a monic
twelve $D$, write $Z=\pi_D N,\ R=\rho_D N$. Put
$$
   I=(17,16,15,14,13,11,10,9,7,6,5,3),\qquad
                  \mathcal T=\langle X^i:i\in I\rangle .
$$
A correction $U\in\mathcal T$ is realized when a genuine
seven-product output $Y$ has
$$
  Z-Y=U,\qquad D\in V,\qquad R\in\rho_D W.
                                                               \tag{1}
$$
Here $V$ is the same four-product space as in that program and
$W$ is its true six-product space with two real parallel
products. The resulting genuine history 39 output is $N-DU$.
There is no change of marks at the last step. In particular all
twelve remainder entries are correct in (1).

## 1. Two signs and arbitrary large corrections in one slot

There are two choices of $(i,\sigma)$, namely
$$
                          (17,+1),\qquad (3,-1).
$$
Set $\epsilon=2^{-144}$. For every nonzero real $\lambda$ with
$$
     |N_j|\le\epsilon|\lambda|^{56-j}\qquad(0\le j\le54),          \tag{2}
$$
every $U\in\mathcal T$ satisfying
$$
       \left|U_j/\lambda^{44-j}-\mathbf1_{j=i}\right|\le\epsilon
                        \qquad(j\in I)                           \tag{3}
$$
is realized. The divisor depends on $N,U,\lambda$.
Both $Y$ and $N-DU$ are regular in their original real
charts. The divisor satisfies the logarithmic and scalar
constraints of RESIDUE-SCALAR with $h\ne0$ and
$$
       \operatorname{sgn}(R_{11}/h)=\sigma,\qquad
                 \partial_{D_0}\Phi(N,D)\ne0 .
$$
Both six-by-six tests of [FIFTH-MARK](FIFTH-MARK.md), for either ordered mark,
are invertible as well.

In particular one can take $U=q X^i$ for **every** sufficiently
large $|q|$, with either sign. Thus every $N$ admits true
simultaneous matching of the entire remainder and of every
quotient coefficient except a single specified one, in either
of the two displayed slots with the corresponding residue sign.
Both unbounded directions use the same choice of $i$.
The sign of $R_{11}/h$ is independent of the sign of $q$.

More generally the set of realized corrections contains both
tails of every affine line $U_0+tV_0\subset\mathcal T$ with
$(V_0)_{17}\ne0$. Take $\lambda$ to be the signed 27th root
of the seventeenth coefficient. The other eleven normalized
entries tend to zero. Thus the correction set projects onto
every quotient of $\mathcal T$ by a subspace not contained
in $U_{17}=0$. Projection along the cubic axis is also
surjective by the other choice of $i$.

## 2. Choosing the divisor first

The nine divisor indices used below are
$$
                        J=(10,9,8,6,5,4,3,2,1).
$$
At each of the two centers in §4 there is a vector $d^*$ of
nine such coordinates. The following constants and neighborhoods
may depend on the center. There is a fixed open ball about $d^*$
and a $\delta>0$ such that, whenever (2) holds with $\delta$
in place of $\epsilon$, one can do the following in the stated
order.

1. Choose **any** vector in the ball as
   $(D_j/\lambda^{12-j})_{j\in J}$.
   Complete the two missing rows $D_7,D_0$ on a specified
   local branch of the two scalar constraints, independently
   of what is prescribed next. This gives a relatively open
   nine-dimensional set of divisors at the actual target.
2. Select **any three** distinct members of $I$ and prescribe
   their correction coefficients in (3) with $\delta$ in
   place of $\epsilon$, only at these three indices.
   There are true programs satisfying (1) with this very divisor
   and these specified coefficients. The other nine corrections
   are determined locally and stay near their central values
   in the normalized variables.

The same ball and $\delta$ work for all 220 choices. The
programs can vary with the choice. Thus at either residue sign,
for any sufficiently large scale and any divisor selected in
step 1, any three slots **other than** $i$ can be required
to have zero defect. The regularity and residue conclusions
of §1 are retained. More generally any bounded prescribed data
in these three other slots are allowed by taking the scale
large enough. All statements are uniform over compact sets of
the target and these prescriptions. The ball assertion concerns
the local scalar branch at these centers, with no claim on
every real root of the scalar cubic for given first nine entries.

For an intermediate version, take $r\le9$
and any $r$ slots left free. One can independently prescribe
some $r$ entries among the nine displayed divisor entries
and the other $12-r$ correction coefficients near their
normalized centers. In fact any $r$ columns of the divisor
differential are independent by extension to a nine-column set.
The chosen $r$ divisor entries may depend on the free slots.

**Sharpness for independent $D$.** At a general pair
$(N,D)$ on the scalar and head locus, leaving fewer than
nine quotient coefficients unmatched is impossible for the
simultaneous architecture (1). This includes any finite
choice among sets of at most eight slots, even if selected after
seeing $N,D$. Indeed the scalar locus has dimension
$55+9=64$ and is rational by its complementary
coordinates in [RESIDUE-PAIR](RESIDUE-PAIR.md). Every realization (1) gives
$$
              (N,D)=\big(N'(z)+D(z)U,D(z)\big),                  \tag{4}
$$
where $z$ is an ordinary history 39 program with 55 parameters
as described next. For $U$ in a prescribed semialgebraic set
of dimension at most eight, (4) has image of dimension at most
63. The same argument works for semialgebraic constraints on
$(z,U)$ having fibers of dimension at most eight over $z$.
Taking closure or a finite union does not enlarge the
dimension. Thus at a general $N$ the set of such divisors
has dimension at most eight. The nine-free-slot conclusion
realizes the minimum on open pieces for every $N$.
The count does not say that a special divisor depending on the
whole program cannot allow zero defect.

## 3. True coordinates and the change of readout

We recall the charts to identify the divisor unambiguously.
Use $z_0,\ldots,z_{54}$ in the order of [seven_cubic_reverse.py](seven_cubic_reverse.py)
for its degree-56 case. Let
$$
 \begin{split}
 H&=X^8+z_2 X^6+z_3 X^5+z_4 X^4+z_5 X^3+z_6 X^2+z_7 X,\\
 L&=X^4+z_0 X^2+z_1 X,\qquad T=HL,\qquad
 E=\langle 1,X,X^2,X^4\rangle,\qquad V=E+\langle H,T\rangle .
 \end{split}
$$
The first two gates provide $X^2,X^4$, and the next two provide
$H,T$. For example the third gate can use two quartic factors
with different quadratic coefficients having sum $z_2$.
Their two linear coefficients are uniquely solved to give
$z_3,z_5$ in rows five and three, with all remaining
adjustments in $E$.

Use the polar data of the same chart
$$
 A=M^2-N_0^2+\kappa(R_0^2-K_0^2),\qquad
 B=MR_0-N_0K_0,\qquad\kappa=z_{23}>0 .
$$
Here $M$ is $T$ plus the four coefficients $z_8,\ldots,z_{11}$
on $(H,X^4,X^2,X)$, $R_0$ is $H$ plus $z_{12},z_{13},z_{14}$
on the last three of that list, and $N_0,K_0$ use the next
two groups of four coefficients on the full list.
The two actual products are
$$
      P_\pm=(M\pm\sqrt\kappa R_0)^2-(N_0\pm\sqrt\kappa K_0)^2 .
$$
Thus $W=V+\langle A,B\rangle$, with $A,B$ monic of
degrees 24 and 20. Use $[a:b]$ for a combination of
the first $b-a$ vectors of $(X,X^2,X^4,H,T,B,A)$ with
coefficients $z_a,\ldots,z_{b-1}$. Put
$$
  F_0=A+[24:30],\quad G_0=B+[30:35],\quad
  Z_0=F_0 G_0,\quad g=[35:42],\quad c=z_{53},
$$
$$
 D=T+[42:46]+c,\qquad
 N'=(Z_0+g)(D-c)+[46:53]+c Z_0+z_{54}.                           \tag{5}
$$
It is essential to include $c$ in the divisor. We solve
$N=N'+DU$. The result (1) follows since
$$
    N'=D(Z_0+g)+w_*,\quad w_*=[46:53]+z_{54}-cg,\quad
    Y=\pi_D N'=Z_0+g+\pi_D w_* .
$$
Here $\pi_D W\subseteq V$ by [COMMON-FIBER](COMMON-FIBER.md).
The actual lower program merely changes its readout, while
the actual eighth product uses (5). The shifted identity with
$DU$ is a test on polynomials and does not claim $DU$
is free. Conversely, given (1), choose any $w_*\in W$
representing $R$, then use $D(Y-\pi_Dw_*)+w_*$.
Absorb the constant in the inner old shift into the final
readout. After moving constants of the factors into old
readouts and using the polar pair, these are exactly (5).
All normalized cases of (1) with the stated ordinary pivots
are covered. Indeed the distinct leading degree-20 difference
of the two products lets one take the half sums and scaled
half differences of the two pairs of operands. Their ordering
makes the spacing positive. This is the polar change of basis
in CUBIC-LINE.

The three logarithmic drops of $Y$ are those of $Z$,
since the added $U$ has degree at most 17. The constraints
$[N]=5[H]+4[L]$ and $\Phi(N,D)=0$ follow from the
products and from $R\in\rho_D W$, as in RESIDUE-SCALAR.
At the two centers $h=\operatorname{res}(H/L)\ne0$.
In the first constraint $5[D]-[N]$ must be a quartic
head, fixing $D_7$ with coefficient five. Then $H,L$
are the unique recovered basis from RESIDUE-SCALAR with
constant term of $H$ zero. None of these entries depends on
$D_0$. Thus $\partial_{D_0}\Phi\ne0$ gives the remaining
coordinate $D_0$ locally, as needed for step 1 of §2.

## 4. Interval proof and simultaneous ranks

Run the following with assertions enabled, python-flint and
the existing `seven_cubic_reverse.py` on the Python import path.

~~~
python -B quotient_correction_arb.py
python -B quotient_correction_forward.py
~~~

The inputs are [quotient-seed-17.txt](quotient-seed-17.txt) and [quotient-seed-3.txt](quotient-seed-3.txt), each containing
55 integers in units of $10^{-17}$. The recorded output is in
[quotient-correction-replay.txt](quotient-correction-replay.txt). The proposal process was a short
least-squares fit of (5) with the divisor correction, using
previous axis points as starting proposals. Only the integer
data and the independent real-product interval check are needed
for proof.

At each $i$ solve
$$
        \Psi(z)=N'(z)+D(z)U-N=0
$$
in rows $0,\ldots,54$, starting with $U=X^i,\ N=X^{56}$.
The two leading entries at degrees 55,56 are automatic.
The existing reverse chart returns $N'-X^{56}-X^3$ on the
55 tested rows. The checker restores the cubic, then adds
the divisor correction and its derivative. Four midpoint
Newton proposals use 352-bit balls.

Let $z_*$ be the resulting dyadic center, $P$ a fixed
midpoint preconditioner, $a=2^{-100}$. Write $J_z$ for
the derivative in $z$ at any point of the closed maximum
norm box of radius $a$. For **all** normalized targets
within $2^{-144}$ of the monomial and corrections within
$2^{-144}$ of $X^i$ in the twelve entries, the checker
verifies
$$
       \|P\Psi(z_*)\|_\infty<a/8,\qquad
       \|I-PJ_z\|_\infty<1/4 .
$$
The iteration $z\mapsto z-P\Psi(z)$ is a strict contraction
into the box. Its fixed point is a true solution and $J_z$
is invertible. All following interval checks are on the
same boxes, including both the target and correction parameters.
Thus local inverses from the implicit function theorem are
regular and analytic. They agree on overlaps within each
box by uniqueness.

The resulting enclosures include
$$
\begin{array}{c|ccc}
 i&h&R_{11}/h&\partial_{D_0}\Phi\\ \hline
17&(-1.87,-1.86)&(0.0027,0.0028)&(0.25,0.26)\\
3&(0.61,0.62)&(-0.30,-0.29)&(-0.28,-0.27)
\end{array}
$$
For the derivative, differentiating $N=DZ+R$ and reducing
modulo $D$ gives $\partial_{D_0}R=-\rho_D Z$. The same
linear residue functional as in RESIDUE-SCALAR therefore
tests $\partial_{D_0}\Phi$.

The code checks the original upper differential at (5)
and the original lower differential after absorption
of the two old readouts on $A,B$. In detail add
$z_{41}$ to $G_0$ and $z_{40}-z_{41}z_{29}$ to $F_0$,
then recover the remaining readout by descending pivots in $V$.
This has product equal to $Y$ modulo $V$ by §3. This
exact identity is why interval evaluation at the recovered
coordinates suffices. The tests establish nonzero determinants
of both derivatives and also the low residue minor on rows
10,11 of the reductions of $A,B$. For either true mark,
the matrix of FIFTH-MARK uses $P_\pm=A\pm2\sqrt\kappa B$
and $b=z_{29}\mp2\sqrt\kappa$. The two finite power series
recursions in the code simply multiply out $C(P_\pm+bC)=Y$
and $(P_\pm+2bC)Q=C$ in descending powers through drop 14,
which suffices for the last row of that matrix. Both
determinants exclude zero.

At fixed $N$, the derivative of the nine divisor entries
$D_J$ with respect to the twelve coefficients of $U$ is
$$
   -\left(\frac{\partial D_J}{\partial z}\right)
              J_z^{-1}[\,D X^k\,]_{k\in I} .                       \tag{6}
$$
The code drops the common sign and checks **all 220** determinants
of nine columns by interval solution of the linear system and
direct $9\times9$ interval determinants. None contains zero.
In particular we can choose the divisor coordinates and any
three remaining correction entries together as local analytic
coordinates. Apply the implicit function theorem once per
choice and take the intersection of the finitely many target
neighborhoods. This proves the common neighborhoods in §2.
The same argument with a nonzero smaller minor gives the
intermediate statement.

**Independent calculation.** The [first check](quotient_correction_arb.py) uses reverse differentiation through the two actual products. The [second check](quotient_correction_forward.py) starts again at the two rational inputs, uses the expanded $A,B$ and takes forward derivatives by adding $X^{64}$ to one scalar and reading the coefficient block starting at 64. Each term of variation order $d$ has the form $X^{64d}$ times an ordinary polynomial of degree at most 56, by the structural bounds of (5). The blocks cannot overlap. Five midpoint iterations in 384-bit balls give a contraction on a box of radius $2^{-98}$ for the same whole two data boxes, with derivative defect below $1/8$. The original upper and recovered lower determinants are again nonzero, with both required residue signs.

For the nine-row derivative write the matrix in the second check as $(B_0,B_1)$, using its first nine columns for $B_0$. The checker verifies that $B_0$ is invertible, then that the vertical stack of $-B_0^{-1}B_1$ and the three-dimensional identity has every three-row minor nonzero. Indeed this stack is a kernel basis. Projection in that kernel to three selected coordinates is injective exactly when the complementary nine columns of the original matrix are independent. This changes the determinant tests as well as the coefficient derivative algorithm.

## 5. Transfer from the boxes to every target

Normalize the target by $X\mapsto\lambda X$ and division by
$\lambda^{56}$. The divisor and quotient are normalized in
degrees 12 and 44. Under the inverse substitution every ordinary
coefficient of a polynomial of assigned degree $d$ is
multiplied by $\lambda^{d-j}$ in row $j$. All products,
remainder identities and readouts used here are homogeneous in
these degree deficits. For a negative scaling the two position
labels may also be exchanged. The squared spacing stays positive.
Thus (2) and (3) put the normalized data in the interval boxes
and the entire construction can be transported back by actual
real operations. The two ordinary real ranks are unchanged since
the coordinate transformations are invertible. The ratio
$R_{11}/h$ scales by $\lambda^{45-5}=\lambda^{40}$,
so both signs of scale give its stated sign. This proves the
two global assertions.

## 6. Scope

The change of variables $(N,U)\mapsto z$ at fixed $U$
is locally regular for the **modified** equation, and the
unmodified maps are regular at their actual outputs $Y,N'$.
The correction itself is allowed to vary. On the two principal
axes its nonzero coefficient is arbitrarily large in magnitude.
The two tails are not joined at finite parameters by this
argument. Nothing here implies that zero is in the closure
of the correction set at every target. In particular neither
full density at 56 nor its comparison to full density at 44
follows from these open regions alone.

There is a concrete limitation on using only these four ends
for a crossing. For fixed $i$, the opposite tails have opposite
signs of both $h$ and $\partial_{D_0}\Phi$, since these
scale by $\lambda^5$ and $\lambda^{37}$, respectively.
They cannot be joined while retaining either of those nonzero
conditions. Ends from different choices of $i$ have opposite
signs of $R_{11}/h$. In particular a connected continuation
between them preserving $h\ne0$ must pass through $R_{11}=0$.
These restrictions concern only the reported ends, with the
particular guards stated. They leave other inverse sheets and
a continuation through a failing guard open.
