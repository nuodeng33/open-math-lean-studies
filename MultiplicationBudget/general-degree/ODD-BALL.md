# Projected equations and independent ball certificates for odd coefficients

The calculations here apply separately to the [six-product chart](ODD-EVEN-32.md)
and the [seven-product chart](ODD-EVEN-44.md).
Each run uses only the data and equations of its own degree.
The implementation uses forward differentiation after eliminating the final readout
variables and interval arithmetic with Arb. It does not import the seven-product
36-equation verifier.

Write $n=2N$ for the degree, either $32$ or $44$. In the algebra
$U^2=\tau Z+\rho$ use slots $2i,2i+1$ for $Z^i,UZ^i$.
Discard the four free slots $0,1,2,4$.
The leading five prescribed slots $n,n-1,n-2,n-3,n-5$ are $1,0,0,a,\xi$.
In the limiting algebra $\tau=\rho=0$ the next prescribed nonzero odd slot is
$n-3-2d$ with value $q$.

## 1. Signed normalization

For $(a,\xi,q)$ with at least two nonzero entries substitute $(\lambda Z,\mu U)$
and divide the target by $\lambda^N$, where $\lambda,\mu$ may have either sign.
The new triple and multiplication law are
$$
 \left(\frac{a\mu}{\lambda^2},
       \frac{\xi\mu}{\lambda^3},
       \frac{q\mu}{\lambda^{2+d}}\right),\qquad
 (\tau',\rho')=(\tau\lambda/\mu^2,\rho/\mu^2).
$$
Both charts transform by nonzero diagonal changes of input and output rows.
The transformations of the principal polynomials are given on the individual pages.

Set $z=u/2^{36}\ne0$ using the signed integer u in a data row.
For degree 44 put $L=10$. For degree 32 use $L=1,3,6$ at $d=2,3,4$
respectively, then $L=10$ for $5\le d\le13$.
The interval parameter is $v$.

| Mode | $a'$ | $\xi'$ | $q'$ | Range |
|---|---:|---:|---:|---|
| $0$ | $1$ | $z$ | $v(Lz)^d$ | $[-1,1]$, with $z>0$ |
| $\sigma=\pm1$ | $1$ | $zv$ | $\sigma(Lz)^d$ | $[0,1]$ |
| $\pm2$ | $0$ | $1$ | $z$ | one point of the indicated sign |

If $a=0$, choose the last mode with $z$ of the sign of $q/\xi$ and use
$\lambda=((q/\xi)/z)^{1/(d-1)}>0,\ \mu=\lambda^3/\xi$.

Otherwise put $C=\xi/a,\ Q=q/a,\ \mu=\lambda^2/a$.
For $C\ne0,\ |Q|\le (L|C|)^d$ take mode zero,
$v=Q/(LC)^d,\ \lambda=C/z$. In the remaining case put
$\epsilon=\operatorname{sgn}(C)$, using $+1$ at zero. Take
$$
 \sigma=\operatorname{sgn}(Q)\epsilon^d,\qquad
 v=L|C|/|Q|^{1/d},\qquad
 \lambda=\epsilon |Q|^{1/d}/(Lz).
$$
Then $C/\lambda=zv$ and $Q/\lambda^d=\sigma(Lz)^d$,
also for negative z and odd d. First choose the mode and v, then use the z recorded
on the subinterval containing v. This handles both endpoints and the cases $q=0$
or $\xi=0$.

We will also need a uniform perturbation bound when
$\max(|a|,|\xi|)=|q|=1$. For each record define
$$
 L_*=\begin{cases}
  1 &\text{mode }0,\\
  \max(1,(L|z|)^{N-3})&\text{mode }\pm1,\\
  \max(1,|z|^{(N-3)/(d-1)})&\text{mode }\pm2.
 \end{cases}
$$
Each of $\tau,\rho$ and the remaining active inputs is multiplied by a factor of
absolute value at most $L_*$. Indeed the other even and odd factors are
$\lambda^{i-N}$ and $\mu/\lambda^{2+j}$ for $i\ge3,\ 2\le j\le N-3$.
In mode zero $1/|\lambda|\le Lz\le1$ by the data and the case inequality.
If $|a|<1$, then $|\xi|=1$ so $1/|\lambda|=|a|z$, which also controls the division
by a in the odd factors. In modes $\pm1$ we have $|a|=1$, since $L\ge1$.
In the point modes $|\xi|=1$.
These bounds also give $|\lambda/\mu^2|,|\mu|^{-2}\le L_*$ because $N-3\ge4$.

## 2. Two independent projected systems

For six products write
$$
 W=(D(M-N_0)+V)(M+N_0),\qquad Y_*=W+\beta D .
$$
Here $N_0$ denotes the half-difference in the [degree-32 formula](ODD-EVEN-32.md).
$D_8=1$, so at the limiting target eliminate $\beta$ by replacing W with $W-W_8D$.
This leaves 23 variables and 23 rows.

For seven products replace the mean and mixed products by
$$
 \begin{aligned}
 X_\pm&=M\pm N_0,\qquad Y_\pm=R_0\pm K,\\
 B&=(X_+Y_-+X_-Y_+)/2,\qquad
 A=X_+X_-+\kappa Y_+Y_-,\\
 W&=(A+x_{22}B+[23]_{\mathcal V})(B+[29]_{\mathcal V}).
 \end{aligned}
$$
Here $N_0$ and $\mathcal V$ are the polynomial $N$ and the basis V of
[SEVEN-CONE-44](SEVEN-CONE-44.md).
Replace W by $W-W_{12}T_0-W_8H$. Indeed $(T_0)_{12}=H_8=1$,
$(T_0)_8=H_{12}=0$. This leaves 34 variables and 34 rows.
For an actual target, add back its prescribed pivot entries times the same basis
polynomials before imposing the other rows. Elimination has determinant one up to
ordering, so projected nonsingularity implies nonsingularity before projection.

The [ball verifier](odd_ball.py) differentiates each scalar through addition
and multiplication using forward tangents with one entry per active variable.
The [separate check](odd_physical.py) evaluates the alternative formulas over
the rationals and checks all columns at a test point by interpolation at
$0,1,\ldots,15$ along each coordinate. This suffices for the check because the
degree of the projected polynomials in the variables is at most 15.
The largest degree in the seven-product chart is bounded successively by 2 in
$H,T_0$, 3 in the factors $M,N_0,R_0,K$, 6 in B, 7 in the other factor of W,
13 in W and 15 after projection. The six-product bounds are smaller.

## 3. An interval proof for every record

Each record gives d, mode, u, two integer endpoints and a list of $n-8$
integers in units of $10^{-15}$. Degree 32 appends L.
The last one or two seed entries are discarded by the elimination in §2.
The endpoints are in units of $2^{-16}$, with $[0,0]$ in the point modes.
The verifier checks all partitions and signs and parametrizes each interval
affinely by $t\in[-1,1]$.

For each t let $f_t$ be the projected equations in §2 including the subtraction
of the prescribed odd entry q. The following construction is a posteriori.
Neither the seed nor an approximate inverse is assumed valid.

1. From three midpoint Newton steps and a recursive coefficient prediction,
   obtain a polynomial $p(t)$ in the variables. Compute $f_t(p(t))$ and its
   full Jacobian $J(t)$ with ball polynomial arithmetic.
2. Truncate J after order k, denoting the result by $J_c$.
   Use coefficient recursion to propose a matrix polynomial $D(t)$ approximately
   inverse to $J_c$. Every coefficient of $I-DJ_c$ is enclosed, and the omitted
   tail of J is bounded separately.
3. For scalar polynomials take absolute coefficient sums. For vectors take
   the maximum of these sums. For a matrix polynomial one may first take
   maximum row sums of each coefficient matrix, then sum over orders.
   With these conventions take upper bounds
   $$
      \delta\ge\|f_t(p(t))\|,\quad M\ge\|D\|,\qquad
      E\ge\|I-DJ_c\|+M\|J-J_c\|.
   $$
4. Bound every component of the Hessian in absolute row sum on the
   radius-$2^{-24}$ box about $p(t)$. Replace the variables by their norm
   plus $2^{-24}+e$, every subtraction by addition and external parameters by
   their norms. Twice the coefficient of $e^2$ in a row bounds the sum of
   absolute values of all its second derivatives there. Denote the largest
   such bound by H. The first-order coefficient for each guard supplies its
   variation bound. Check the guard's constant coefficient against its tail
   and its variation at the chosen radius, retaining the required sign of
   $\kappa$ for degree 44.
5. Choose a dyadic radius $2^{-85}\le r\le2^{-24}$, then verify
   $$
                    E+M(\delta/r+Hr)<1.                              \tag{1}
   $$
   The sole use of ordinary floating point in the numerical test is to propose
   the integer exponent of r. The inequality itself uses Arb enclosures at
   188 bits. Power series truncations are used to predict p and extract the
   Hessian bound. No corresponding truncation of $f_t(p(t))$ is used.

Inequality (1) proves that $x\mapsto x-D(t)f_t(x)$ maps the radius-r box into
itself and contracts there. It also implies nonsingularity at the fixed point.
For degree 32 the [61 records](odd-even32.json) have largest certified upper
bound $0.007176097$. For degree 44 the [93 records](odd-even44.json)
have largest certified upper bound $0.001727462$.
These bounds concern the projected equations and the new preconditioners.

## 4. A uniform buffer for ordinary multiplication

Consider triples with $\max(|a|,|\xi|)=|q|=1$ before §1's substitution.
Allow arbitrary perturbations of the remaining active rows, including the
eliminated ones, and of $\tau,\rho$, with each entry at most $2^{-192}$ in
absolute value before substitution. Afterward their common bound is
$\eta=2^{-192}L_*$.

The verifier uses a second bound C for both the projected residual and its
first derivative under these changes. Use a polynomial majorant with all
absolute coefficients summed over the slots. At $|\tau|=|\rho|=1/2$ the
two outputs of an odd-odd multiplication have weights summing to one.
Use each variable's norm plus $2^{-24}+1$ and the external coefficient norms.
Thus each linear combination is bounded by the sum with absolute coefficients,
and products by products of bounds. If B bounds the sum for the unprojected W,
then one may take
$$
          C=(B+1)(1+\|D_{\rm poly}\|)\quad\hbox{or}\quad
          C=(B+1)(1+\|T_0\|+\|H_{\rm poly}\|)
$$
for six or seven products, respectively.
Here $D_{\rm poly},H_{\rm poly}$ denote gate polynomials, with the same
majorant convention. The extra one allows unit disturbances of the individual
target slots. For seven products one may use the algebraically identical
$B_{\rm mix}=MR_0-N_0 K$ in forming the majorant.

Every term of the change contains a factor from a perturbed input, so it gains
a factor at most $2\eta$ relative to that majorant. This applies also after
differentiation in x. Indeed the spare unit on every variable bounds the
row sum of first derivatives by the coefficient of e in the nonnegative
expansion with a common increment e, evaluated in total at $e=1$.
Thus the changed residual and Jacobian differ from their limiting counterparts
by at most $2C\eta$ each throughout the box.
All guards used here are independent of the perturbed inputs at fixed x.
The verifier checks $L_*\le2^{40}$, $2C L_* M(1+1/r)<2^{185}$ and
$$
                  E+M(\delta/r+Hr)+2C\eta M(1+1/r)<1 .
$$
The buffer is a conservative sufficient radius. It is not optimized.

## 5. Global test in ordinary coefficients

Write $B_0=X^2+c_*$, $c_*=Y_{n-2}/N$ and
$$
       Y=P(B_0)+X\sum_{j=0}^{N-2}r_j B_0^{N-2-j}.
$$
Assume $(r_0,r_1)\ne(0,0)$ and at least one nonzero $r_j$ for
$2\le j\le N-3$. Let T be the unique positive solution of
$$
       A_T=\max(|r_0|,|r_1|T)=\max_{2\le j\le N-3}|r_j|T^j .
$$
Uniqueness follows because the ratio of the right side to the middle
expression increases strictly from zero to infinity.
Choose any maximizing index d on the right. Put $Z=TB_0,\ U=A_T T^2 X$
and multiply Y by $T^N$. The triple becomes
$(r_0/A_T,r_1T/A_T,r_d T^d/A_T)$ with the normalization in §4.

Consequently a regular exact real program exists whenever
$$
 \boxed{\quad
 \max\left\{
   \max_{3\le i\le N-2}|P_i|T^{N-i},
   A_T^2 T^3,\quad |c_*| A_T^2 T^4,\quad
   \max_{\substack{2\le j\le N-3\\ j\ne d}}
                          \frac{|r_j|T^j}{A_T}
        \right\}\le2^{-192} .
 \quad}                                                               \tag{2}
$$
The leading even slots are automatic and the remaining four slots are free.
This is independent of the relative sizes or signs of the first two odd terms.
Use the six-product or seven-product chart according to n. The proof in each
case uses only the corresponding records.
