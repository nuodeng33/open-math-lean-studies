# A real sixth product on the terminal pencil of history 55

Work over the reals with centered monic inputs of degree 56.
Use the notation of [DOUBLE-CROSSING §§2–4](DOUBLE-CROSSING.md).
In particular $R=[N^{1/8}]_+$, $H=[N^{1/4}]_+$,
$$
 N=R^8+4AR^6+4BR^5+\cdots,\qquad H=R^2+A,\qquad D=[A^2/R]_+ .
$$
All coefficients in the expansion in $R$ have degree at most six.
For general data define $r,\kappa,t_*$ by
$$
 B=(B_6/A_6)A+rD+\kappa(X^4+t_*X^3)+\Pi_2 .
$$
Here $A_6\kappa\ne0$ and $D_5=A_6^2$.

**Theorem.** For every general $N$ there exist $C,K_0>0$ such that
for every $K>K_0$ and every finite real $t$ with
$$
                       |t-t_*|\ge C K^{-1/2}                         \tag{1}
$$
there is a real terminal datum of history 55 with this target,
this squared leading half-difference $K$ and this quartic slope.
Its first five products are real, and **one position** of its
two-position pencil is an actual real sixth product. The fifth
product is regular. The single-position equations below are also
regular. In particular any fixed $t\ne t_*$ works for all sufficiently
large $K$. The datum is allowed to depend on $t$.

Concretely we obtain real monic $M,J$ of degrees 28 and 21,
$h=\pm K^{-1/2}$ and a true five-product space $\mathcal W$ with
pivots $0,1,2,4,6,7,14$, such that
$$
 N-(M+J/h)(M-J/h)\in\mathcal W,\qquad
 M+2LJ/h\in\mathcal W+\mathbb R P
$$
for a real $L$ and a product $P$ of two elements of $\mathcal W$.
All coefficients of the target are fixed. A second distinct real
position on this same pencil would suffice to complete the eight
products. Section 5 proves that completing this particular tail
is impossible. The question for other data at the same target remains open.

## 1. Keeping both unscaled quotient rows

Take any regular shape $(\ell,k)$ with $\gamma\ne0$ in
[the terminal expansion](TERMINAL-55.md) and use the actual factors
of DOUBLE-CROSSING (6), with target $N$ and no variations. Write
$J$ for the degree-21 polynomial called $Q$ in TERMINAL-55. Put
$$
 C_h=[J/H]_+-\ell/h,\quad R_h=C_h-hc A_h,\quad
 Q_t=X^4+tX^3,\quad I_h=\langle A_h,Q_t,\Pi_2\rangle,\quad
 V_h=I_h+\mathbb R R_h,\quad \mathcal W=V_h+\mathbb R H .
$$
The terminal readout belongs to $\mathcal W$. The transfers with
labels $2,B,D$ use the block of DOUBLE-CROSSING (7) and right sides
$4u^6-\omega,4u^5,-u p_2q_2$, respectively. If $m_i,j_i$ are the
mean and half-difference of the two solutions, superscripts denote
coefficients in $u$. As in that calculation, $c=j_2^2$,
$s_i=j_i^2$, $b_i=(w_i-\beta s_i)/\gamma$, $a_i=s_i-c b_i$ for
$i=B,D$. For any such coefficients use bold letters for the
combination with $B,D$, so $\mathbf a=a_BB+a_DD$. We have
$$
 C_h=R+hcA+h^2\mathbf s+O(h^3),\quad
 A_h=A+h\mathbf b+O(h^2),\quad R_h=R+h^2\mathbf a+O(h^3).
$$

With $P_0=p^2>0$, $p>0$, define
$$
\begin{split}
 d&=2cL^2+2(1-j_2^1)L-m_2^1,\qquad y=d/(2p),\\
 Z_1&=z_A A_h+z_Q Q_t+z_2X^2+z_1X,\qquad
 Z=pR_h/h+y A_h+hZ_1,\\
 \mathcal F&=(H+LC_h/h)^2-Z^2-M-2LJ/h.
\end{split}                                                       \tag{2}
$$
The equation $\mathcal F\in\mathcal W$ gives the required position
by multiplying the real factors $H+LC_h/h\pm Z$.
It has eight rows. Indeed $\deg\mathcal F\le14$ since
$M-H^2,HC_h-J\in\Pi_{14}$. Subtract the fourteenth coefficient
times $H$, write the result as $Rg+f$ with $g,f\in\Pi_6$, then
subtract $g(0)R_h$ and update $g,f$. Require
$$
              g=0\quad\bmod\ \mathbb R,\qquad h f=0\quad\bmod\ I_h .
                                                                    \tag{3}
$$
For nonzero $h$ these are equivalent equations. Both low rows in
(3) use the same factor $h$. There is no extra division of a high
row by $h$.

Here is the limit, valid for an arbitrary fixed slope. Put
$F=1/2-m_2^0+2L(\ell-j_2^0)-(L^2-P_0)$ and
$$
\begin{aligned}
 U_i&=-F b_i+(\ell+2Lk)a_i-2L j_i^0-m_i^0,\\
 V_i&=2L^2s_i-2P_0a_i-d b_i-2L j_i^1-m_i^1
              +\mathbf1_{i=D}\big((1+cL)^2-d^2/(4P_0)\big).
\end{aligned}                                                       \tag{4}
$$
The rows extend analytically with values
$$
        g=\mathbf V-2p Z_1\quad\bmod\ \mathbb R,\qquad
        h f=\mathbf U\quad\bmod\ I_0                                 \tag{5}
$$
at zero. To check this directly, $m_2^2=2$ and
$m_B^2=m_D^2=0$. The terms of degree above 14 cancel, including
the pair of terms in $2hL R^2\mathbf s$. The $RA/h$ term cancels
by the choice of $y$. The remaining $R^2/h^2$ coefficient is
$L^2-P_0-1/2-2L\ell$, so replacing $R^2$ by $H-A$ leaves
$FA/h^2$. The term $-(\ell+2Lk)R/h^3$ is reduced by $R_h$.
Reducing $FA/h^2$ by $A_h$ therefore gives, together with the
preceding reduction, $(-F\mathbf b+(\ell+2Lk)\mathbf a)/h$
to leading order. All pure constants are free. The remaining low
terms at that order are $(-2L\mathbf j^0-\mathbf m^0)/h$.
At high order zero, $-Z^2$ contributes
$-2P_0\mathbf a-d\mathbf b-2pZ_1-y^2D$ after division by $R$.
The positive square contributes $2L^2\mathbf s+(1+cL)^2D$,
and the two terminal terms contribute
$-2L\mathbf j^1-\mathbf m^1$. This proves (5). In particular the
reductions by the moving $A_h,R_h$ have been made **before**
taking the limits of the projected rows.

## 2. Two universal solutions in four scalar variables

The following constants are independent of every target coefficient.
There are two simple real zeros of
$$
 U_B=U_D=V_B=V_D=0\quad\text{in }(k,\ell,L,P_0),                    \tag{6}
$$
with invertible terminal block, $P_0>0$, $\gamma\ne0$. Their
approximate locations and the strict inequalities used are
$$
\begin{array}{c|rrrr|l}
 &k&\ell&L&P_0&\text{inequalities}\\ \hline
 1&-2.51823&1.08885&0.80139&1.89949&
 a_B<0,\ 8a_B+a_D>0,\ b_B>0,\ 8b_B+b_D<0\\
 2& 1.09162&1.59648&0.39813&0.21263&
 a_B>0,\ 2a_B+a_D>0,\ b_B>0,\ 2b_B+b_D>0
\end{array}
$$
Thus for every $r$ at least one solution has
$$
                  a_*=r a_B+a_D>0,\qquad b_*=r b_B+b_D\ne0 .       \tag{7}
$$
Use the first for $r\le8$ and the second for $r\ge2$. Their
overlap is useful. Only (7) is needed for the fifth product.

The [interval proof](one_mark_55.py) uses python-flint at 256 bits
with assertions enabled. For the three transfers it solves
$2m m_i-2j j_i+w_i=\mathrm{rhs}$ by first assigning
$j_i^2=j_i^1=0$ and solving rows 6 through 3. It then adds the two
shape derivatives with coefficients $j_i^2,j_i^1$. The remaining
matrix, up to sign, is the Jacobian of $(\beta,\omega)$ in
$(\ell,k)$ from TERMINAL-55. Four first-order series evaluations
give the Jacobian of (6). Write $G$ for its four left sides.
The decimal seeds are refined to dyadic centers $x$ by midpoint
iterations. With $e=2^{-88}$ and the closed sup-norm ball $B_e(x)$,
the script verifies for $Y=DG(x)^{-1}$ that
$$
 \|Y G(x)\|_\infty<e/4,\qquad
 \sup_{z\in B_e(x)}\|I-Y DG(z)\|_\infty<1/4 .
$$
The second norm is the maximum absolute row sum. All denominators
are separated from zero and the displayed signs hold on each box.
The map $z\mapsto z-YG(z)$ is a strict contraction into the box
and $DG$ is invertible throughout. This proves the exact assertions
on both zeros.

## 3. A true position for the prescribed target and slope

For $t\ne t_*$ the images of $B,D$ form a basis of $\Pi_6/I_0$.
Indeed the fifth coefficient of $D$ is nonzero, and after eliminating
$A,D$ the polynomial $B$ leaves $\kappa Q_{t_*}$ modulo $\Pi_2$.
In the quotient by constants the six polynomials
$B,D,A,Q_t,X^2,X$ therefore form a basis.
At either zero in §2, set all four $z$ coordinates to zero.
In these bases the leading equations (5) are precisely (6)
and the four entries of $-2pZ_1$. Their derivative in the eight
unknowns is invertible. The real analytic implicit function theorem
solves (3) for both signs of sufficiently small $h$.

We give the uniform version of this argument. At each finite $t$
split the high six rows in the basis
$A,Q_t,X^2,X,X^5,X^3$ modulo constants, using $A$ fixed at $h=0$.
Represent the low two rows by the coefficients on $X^5,X^3$ after
eliminating $A_h,Q_t,\Pi_2$. These operations are analytic even
at $t=t_*$. The last two high rows and the two low rows at $h=0$
are the matrix $\Psi(t)$ on $\mathbf V$ and $\mathbf U$ respectively,
where the columns of $\Psi$ are the reduced coordinates of $B,D$.
Its determinant has a simple zero at $t_*$. For $t\ne t_*$ multiply
both pairs by $\Psi(t)^{-1}$. Their new equations are (6) plus
$h/(t-t_*)$ times functions analytic near $t_*$. Put
$h=\rho(t-t_*)$. The equations now extend analytically across
$t=t_*$ with exactly the above invertible derivative at $\rho=0$.
All terms from the changing projections beyond (5) are retained
in the terms proportional to $\rho$. This proves uniform solvability
when $|h|/|t-t_*|$ is sufficiently small near $t_*$. It does not
give a solution at $t=t_*$ itself.

At large $|t|$ use $s=1/t$ and replace $Q_t$ by $X^3+sX^4$ in
all the spaces and in the variable $Z_1$. Use $X^4$ in place of
$X^3$ for the complementary direction. Now $\Psi$ is invertible
at $s=0$ since $\kappa\ne0$. This chart gives uniform solvability
at both ends of the slope line. Only finite slopes are used for
the actual products. Compactness covers the intervening regions.
All solutions stay arbitrarily close to the selected universal
zero by increasing $C,K_0$ in (1). The derivatives in the eight
unknowns stay nonsingular for every such finite $t$.

## 4. A regular fifth product on the same datum

Use
$$
 C_0=A_h/(A_h)_6,\qquad T_0=R_h-(R_h)_6 C_0 .
$$
These give $V_h=\langle C_0,T_0,Q_t,\Pi_2\rangle$, which is always
attainable in four products for finite $t$ by
[QUARTIC-56 §1](QUARTIC-56.md). We use [FIFTH-55](FIFTH-55.md)
with these analytic normalizations. For a fixed shape, writing
$C_0=A/A_6+h\eta+O(h^2)$ and $T_0=R+h^2\tau+O(h^3)$, one has
$$
 A_6\eta_5=A_6^2 b_*,\qquad \tau_5=A_6^2a_*,\qquad
 2(A_5/A_6)\tau_5-\tau_4=-a_B\kappa .
$$
Thus the nonvanishing and positivity conditions of FIFTH-55 hold
at the selected solution. Its extra condition (6), excluding a
common root of $A_1,A_2$, holds for general $N$ for both solutions.
For each solution it excludes only one value of the free $R_4$
since $D_5,D_4,D_3$ and the limiting zero of $A_2$ do not depend
on $R_4$. If needed one takes the intersection of these two open
conditions. The solutions of (6) in §2 are independent of $N$.

Take a small closed neighborhood of each selected shape where
these strict conditions persist and the sign of $b_*$ is fixed.
For **every fixed shape** in this neighborhood and every sufficiently
small nonzero $h$, the closed interval of exceptional slopes in
FIFTH-55 has sign $\operatorname{sgn}(h b_*)$. This statement is
uniform in the neighborhood, by the simple limiting roots of the
rescaled discriminant and the strict nonvanishing tests there.
The position just constructed uses a shape depending on $(t,h)$.
It lies in that same neighborhood at either sign of $h$. For $t\ne0$
take the sign making $h b_*$ opposite to $t$, and at zero use either
sign. The prescribed slope is then outside the closed exceptional
interval for the actual shape. This gives a regular fifth product
on the very space used in (2). The theorem follows.

## 5. Why the second product must change the construction

The tail in this theorem has a stronger limitation than just lack of
an existence argument for the second position. **No** pencil on it
can have a second true position once $K$ is large enough for the
given general $N$. This even holds with complex products, without
any assumption on their growth. A neighborhood of $N$ has a common
upper bound for $K$ for complete programs of this form.

Here are two checks with different scopes.

* On the same limiting scale at fixed $t\ne t_*$, $U_B,V_B$ in
  (4) are affine in $L,L^2-P_0$ since $s_B=a_B+c b_B$.
  Their determinant on $L,P_0$ is nonzero at both universal
  solutions. So there is no other limiting $(L,P_0)$ at that
  shape with $P_0>0$. The four $Z_1$ directions are forced as
  well. The local inverse in §3 excludes a nearby different
  solution in those coordinates. The [independent interval check](one_mark_full.py)
  uses the full seven-by-seven coefficient matrix on the two
  quadratic corrections and the constant, differentiating its
  inverse by the linear solve, with a separate contraction at
  radius $2^{-108}$. It verifies the two determinants and signs.
  See [both replays](one-mark-55-replay.txt).
* For an unrestricted second position use the whole program.
  Normalize the monic terminal inputs and drop their constants,
  allowing a full readout in the preceding space. Their
  half-difference still has squared degree-21 coefficient $K$.
  That space has a pivot at 21, so the
  [complete degree-56 list](EIGHT-FLAGS.md) allows only
  history 55 over a general target. In particular an additional
  infinite position giving the 21 directly as a product cannot
  evade the following bound. More explicitly, if such a mark
  existed, one could form 28 first and then 21 as a direct
  product, so that the resulting history would already be
  nondominant.

For history 55 the normalized parameters before imposing the
center include five for the four-product space, eight for
the monic fourteen as a product of two sevens modulo the space,
twenty for the two monic products of fourteens modulo the
five-product space, fourteen for the two monic final inputs
modulo constants and nine for the readout. Each count just
chooses the lower nonconstant coefficients of each monic input.
This gives 56 parameters. The degree-28 products automatically
agree down to row 22. Require their difference to have degree 21,
an open condition. The coefficient at row 55 of $N$ is four
times the thirteenth coefficient of the monic fourteen, which is
the sum of the two sixth coefficients in its inputs. Centering
eliminates one parameter. This gives an irreducible chart of
dimension 55, covering all such realizations by normalization.
The coefficient map to the 55 target entries is dominant by
[EIGHT-FLAGS](EIGHT-FLAGS.md). Thus the polynomial function $K$
of the normalized inputs is algebraic over the output field.
Clearing denominators gives a nonzero relation with leading
coefficient a nonzero polynomial in $N$ alone. The relation
holds on the whole chart, including every possible choice of
labels. Off the zero of that leading coefficient every root
is locally uniformly bounded by the elementary polynomial root
bound. One can simultaneously avoid the proper closed exceptions
from the history list. This also excludes a sequence of completed
programs with these terminal degrees and $K\to\infty$ whose
outputs approach this same general $N$.

Thus for a general $N$ both the one-mark projection and its
failure to extend hold for the **entire** stated tail.
For example on the nonempty general part of the
[quartic exterior](QUARTIC-56.md) there are nevertheless at least two
regular complete realizations of $N$, necessarily with different
terminal data from those on the tail. The same distinction between
a genuine first mark and an actual pair is present at
[degree 44](ONE-DIRECTION.md). These failures do not imply an
open gap over the union of all programs at either budget.
