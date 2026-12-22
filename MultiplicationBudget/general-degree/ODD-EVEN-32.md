# Two leading odd coefficients at degree 32

Use centered monic real targets of degree 32 with six nonscalar products.
Let $c_*=Y_{30}/16$, $B=X^2+c_*$ and write
$$
       Y=P(B)+X\sum_{j=0}^{14}r_j B^{14-j},\qquad
       P_{16}=1,\quad P_{15}=0.
$$
These are triangular coordinates. In particular
$$
         r_0=\gamma=Y_{29},\qquad
         r_1=\Delta=Y_{27}-\tfrac78Y_{30}Y_{29}.
$$

**Theorem.** Fix any center $Y^0$ with $\gamma=\Delta=0$ and at least one
nonzero odd coefficient in degrees $3,5,\ldots,25$.
Let $d\in\{2,\ldots,13\}$ be least with $r_d(Y^0)\ne0$.
The highest nonzero odd degree is $29-2d$.
Every differentiable arc through the center with
$(\gamma',\Delta')\ne(0,0)$ has regular exact real six-product programs
on both sides throughout some punctured interval.

More precisely a target sufficiently near this center without a regular
real six-product program of type B must satisfy
$$
 \boxed{\quad
     s=\max\{|\gamma|^{1/d},|\Delta|^{1/(d-1)}\}
       \ \lesssim\ \max_{2\le j<d}|r_j|^{1/(d-j)}.
 \quad}                                                               \tag{1}
$$
An empty maximum is zero. For $d=2$ the neighborhood off
$\gamma=\Delta=0$ has regular exact programs and the whole neighborhood
lies in the same-degree B closure. For $d>2$ the relative volume in
a radius-$r$ ball of the set without such a regular program is
$$
                                O(r^{3/(d-2)}).
$$
The weakest exponent is $3/11$, for highest odd degree three.
No result on another multiplication budget or on convexity is used.

[Earlier odd weights](../degree32/function-field-abc/DIRECT-MF-19/ODD-WEIGHTS.md)
give a one-leading-coefficient theorem on A.
Here either leading odd coefficient may vanish and all ratios of the pair
are allowed. The proof gives a B program. It does not classify programs at
the center itself or settle $d(6)$.

[Four high entries](B-FOUR-32.md) already gives exact B coverage near centers
with $d=2,3$ on the side $\gamma\ne0$ and closure on $\gamma=0$.
[The joint interior test](../degree32/function-field-abc/DIRECT-MF-19/CUBIC-LIFT.md)
already gives an interior point of the combined closure for $2\le d\le9$.
Indeed the simultaneous conclusions $S\in\mathbb R[X^4+S_{14}X^2/4]$ and $\deg R\le10$
would rule out a leading odd term of degree at least 11.
The four possible highest odd degrees $9,7,5,3$ correspond to $d=10,11,12,13$.
Here (1) gives relative-volume exponents $3/8,1/3,3/10,3/11$, respectively,
and controls transverse approaches even when $\gamma$ vanishes identically.

## 1. The ordinary six products

Work with slots $2i,2i+1$ for $Z^i,UZ^i$ and
$U^2=\tau Z+\rho$. For a genuine polynomial instance
$Z=T(X^2+c_*),\ U=W X$ with $TW\ne0$, hence
$\tau=W^2/T,\ \rho=-c_*W^2$. After multiplying Y by $T^{16}$,
the slots $32,31,30,29,27$ read $1,0,0,a,\xi$ where
$a=\gamma T^2/W$ and $\xi=\Delta T^3/W$.
The four free slots $E=(Z^2,Z,U,1)$ can be formed after the first two
products, $X^2$ and $Z^2$.

Use the following coordinates, with $a,\xi$ treated as prescribed.
Set $h=x_0,\ b=x_1,\ j=x_2,\ k=x_3,\ v=x_4$.
The list skips index 5. Put
$$
 \begin{aligned}
 p&=-3h/2,\qquad e=(a-3v)/2,\qquad w=h(v-e)+\xi/3,\\
 H&=Z^4+hZ^3+vUZ^2+wUZ,\qquad L=Z^2+pZ+eU,\\
 T_0&= Z^6+(h+p)Z^5+(v+e)UZ^4+(w+he+vp)UZ^3
                        +bZ^3+jUZ^2+kUZ,\\
 g&=w-he-vp+2pe=h(10v-5a/2)+\xi/3.
 \end{aligned}                                                       \tag{2}
$$
In particular $(T_0)_7=-hv/2+\xi/3$ and $H_3=h(5v-a)/2+\xi/3$.
The formulas generalize the B chart of [J15 §2](../degree32/function-field-abc/J15/README.md)
to the two generators and keep the two upper odd entries external.

Set $\alpha=(h+1)/2,\ \delta=(h-1)/2$.
Product three gives H modulo E by multiplying
$$
   (Z^2+\alpha Z+(\alpha v-w)U)(Z^2+\delta Z+(w-\delta v)U).
$$
Indeed the extra terms are $\alpha\delta Z^2+(\alpha v-w)(w-\delta v)U^2$.
For product four put
$$
 b_0=b-\tau ve+ph^2,\quad j_0=j-wp+phv,\qquad
 \lambda=(eb_0+pj_0-phw-k)/g .
$$
For $g\ne0$ the fourth product is
$$
 \big(H+\lambda Z^2+(b_0+(h-p)\lambda)Z+(j_0+(v-e)\lambda)U\big)L
                       \equiv T_0+(ph+\lambda)H\pmod E.
$$
The [symbolic check](odd_physical.py) multiplies through by g before
testing this identity and keeps both $\tau$ and $\rho$ arbitrary.

With $[i]_D$ denoting the linear combination of the basis D starting at
$x_i$, set
$$
 \begin{aligned}
 M&=T_0+[6]_{(H,E)},\qquad D=H+[11]_E,\qquad
 N_0=[15]_{(H,E)},\qquad V=[20]_E,\qquad \beta=x_{24},\\
 W_0&=\big(D(M-N_0)+V\big)(M+N_0),\qquad Y_*=W_0+\beta D .
 \end{aligned}                                                       \tag{3}
$$
The last two products are displayed in (3). The polynomial $N_0$ in (3) denotes a half-difference.
The guards $v\ne0$ and $x_{15}\ne0$ are also checked.
Subtract the desired rows, add the free readout and undo $T^{16}$.
The highest five rows of (3) are automatic. At losses $2,3,5$
they agree with $H^3L^2$, giving $3h+2p=0,\ 3v+2e=a$ and
$3(w-hv)-2pe=\xi$. All corrections start at loss four and omit loss five.
Odd-odd products cannot affect these rows because each odd loss is at least
three.

## 2. Limiting systems for all ratios

In $\mathbb R[Z,U]/(U^2)$ and for every $2\le d\le13$ consider
$$
                Z^{16}+U(aZ^{14}+\xi Z^{13}+q Z^{14-d}).             \tag{4}
$$
**Limiting lemma.** Whenever at least two of $a,\xi,q$ are nonzero,
(4) has a real solution of (2)–(3) with invertible derivative in the
24 remaining rows and with $g v x_{15}\ne0$.

The reserved external coordinates are $a,\xi$, and the rows are
slots 3 through 28 omitting 4 and 27. One row can be eliminated exactly
because $D_8=1$. Set $\beta=-[W_0]_8$ and use the other 23 rows.
For an actual target with desired entry $y_8$ this becomes
$\beta=y_8-[W_0]_8$. The omitted row has unit pivot.

Under $(Z,U)\mapsto(\lambda_0 Z,\mu U)$ with $\lambda_0\mu\ne0$,
divide $H,L,T_0,M,D,N_0,V$ by the respective powers
$4,2,6,6,4,6,10$ of $\lambda_0$.
Replace $\beta$ by $\beta/\lambda_0^{12}$. This transforms (3)
as the output divided by $\lambda_0^{16}$.
Free coefficients change diagonally by nonzero factors.
The new guard g is $\mu g/\lambda_0^3$ and the other two guards become
$\mu v/\lambda_0^2$ and $x_{15}/\lambda_0^2$.
Thus the signed normalization of [ODD-BALL §1](ODD-BALL.md) preserves
regularity. Only the 61 six-product [records](odd-even32.json) are used.
The mode with $d=2,\sigma=-1$ has two half intervals. All other modes
use one interval or point. The projected [ball calculation](odd_ball.py)
checks every record with all guards and covers every ratio by the
normalization. This proves the lemma.

## 3. Scaling the two leading entries

Suppose that (1) fails along targets tending to $Y^0$.
After taking a subsequence we have $s>0$, $s\to0$ and
$r_j=o(s^{d-j})$ for $2\le j<d$.
Use
$$
        T=s,\qquad W=s^{d+2},\qquad
        U^2=s^{2d+3}Z-c_*s^{2d+4}.
$$
The even coefficients of $s^{16}Y$ in the new basis are $P_i s^{16-i}$.
The odd ones are $r_j s^{j-d}$. Thus all even slots except the leading one
tend to zero. In the odd slots the intervening ones tend to zero by the
assumption and the lower ones by boundedness.
Take a subsequence on which
$$
      (a,\xi)=\lim(\gamma/s^d,\Delta/s^{d-1}),\qquad
        \max(|a|,|\xi|)=1 .
$$
This gives (4) with $q=r_d(Y^0)\ne0$.
By the limiting lemma and the implicit function theorem all sufficiently
late members of the sequence have real lifts with nonsingular derivative
and all the strict guards.

For each such target keep s fixed on a neighborhood.
Vary $c_*,a,\xi$ directly, solve the 24 rows and restore the four free
slots. This gives a smooth right inverse on the 31-dimensional slice.
The slots are an honest basis in ordinary X at every positive s.
Input translation and leading coefficient scaling give the corresponding
right inverse off the slice as well.
Thus the lifts are regular exact six-product programs, a contradiction.

If $d>2$, each $r_j$ with $2\le j<d$ is $O(r)$ on a radius-r ball.
The two necessary widths for a miss are
$O(r^{d/(d-2)})$ and $O(r^{(d-1)/(d-2)})$ in $\gamma,\Delta$.
Their exponents exceed one, giving the arc conclusion.
They are independent coordinates, so their product divided by $r^2$
gives the relative-volume bound.
At $d=2$ the right side of (1) is zero.
These conclusions allow every remaining coefficient at the center
to be arbitrary.

[ODD-BALL §5](ODD-BALL.md) gives an additional global criterion.
At the scale where the larger of the two leading odd terms balances the
largest lower odd term, the other lower terms and the even entries
are allowed a fixed explicit buffer. This test does not require prior
selection of a center.

## 4. Reproduction

Run `python -B odd_ball.py 32` and `python -B odd_physical.py`
with assertions enabled, python-flint and SymPy.
The [interval replay](odd-ball32-replay.txt) gives $0.007176097$ as an
upper bound for the largest contraction test without the extra buffer.
The same run checks the explicit global buffer separately.
The [ordinary-variable replay](odd-physical-replay.txt) includes
exact derivative tests and four additional ordinary-variable examples
at degree 32. The results use classical proofs with exact or interval checks. No Lean proof is included.

## 5. Independent check without eliminating the readout

The [integer check](odd_even32.py) uses 24 rows and all 24 unknowns,
including $\beta$. Replace the paired product by
$$
     Y_*=D(M^2-N_0^2+\beta)+V(M+N_0)
$$
inside the verification only. Thus the derivatives through $M,N_0$
have multipliers $2DM+V,-2DN_0+V$, respectively. Use reverse
derivatives in this expression. Check every column against an exact
univariate linear coefficient at an integer test point and check
the five top entries as well. For the guard use
$6g=15h(4v-a)+2\xi$. The data and signed modes are unchanged.

The [integer arithmetic](odd_integer.py) implements the contraction
inequality in [the integer proof, §3](ODD-EVEN-44.md) with
$36$ replaced by $24$ in the matrix dimensions. This is a shared
elementary norm estimate, with separate equations and no use of any
degree-44 rank claim. The guard radii and grid are the same.
For $d=2,3$ in mode $+1$, a predictor of degree 24 was insufficient
for this bound. Using degree 42 and retaining the Jacobian and
inverse polynomial to orders 35 and 18 gives strict certificates.
The [replay](odd-even32-replay.txt) has worst bound $0.151689472$
and includes all 61 records. Run `python -B odd_even32.py --jobs 2`.
This second test certifies the limiting lemma. The extra buffer of
[ODD-BALL](ODD-BALL.md) uses the projected interval proof.
