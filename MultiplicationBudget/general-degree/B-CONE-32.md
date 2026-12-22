# A true B solution on a weighted cone of degree-32 targets

Use the real six-product problem starting from $1,X$, with arbitrary real linear combinations. Only six nonscalar products are used. The sufficient condition below gives an **exact** circuit. No limit programs, genericity hypotheses on the labels or choices of signs of the leading perturbations are needed. The case $Y_{29}=0$ is outside this test. The [second real box](B-CUBE-32.md) combines this result with a change of scale and bounds the remaining coefficient volume.

## 1. Statement

Let $Y$ be real monic centered of degree 32, and write
$$
   \gamma=Y_{29}\ne0,\qquad c=Y_{30}/16,\qquad
   Y=P(X^2+c)+\gamma X Q(X^2+c).
$$
This determines real polynomials $P,Q$ uniquely, with $P_{16}=Q_{14}=1$, $P_{15}=0$. Set
$$
 \Omega=Q_{13}=\frac{Y_{27}}{\gamma}-\frac78Y_{30},\qquad
 M=\max\left\{
  \max_{3\le i\le14}|P_i|^{1/(16-i)},\
  \max_{1\le i\le12}|Q_i|^{1/(14-i)},\
  |\gamma|^{2/3},\ |c\gamma^2|^{1/4}\right\}.
$$

**Theorem.** If
$$
                              M\le 9|\Omega|,                       \tag{1}
$$
then $Y$ has a real B program of six nonscalar products. The four omitted coefficients $P_2,P_1,P_0,Q_0$ are arbitrary.

In particular a true B miss with $\gamma\ne0$ must have
$$
                  |Y_{27}-7Y_{30}Y_{29}/8| < |Y_{29}| M/9 .
$$
The test is homogeneous under dilation of $X$ and handles both signs of $\Omega$. For instance all polynomials with $c=0$, $\gamma=1$, $|\Omega|\ge1/9$, $|P_i|,|Q_j|\le1$ on the displayed ranges satisfy (1), irrespective of the four omitted entries. The proof uses an explicit neighborhood of a regular point in the first odd part of the even limit. The point was located by following one of the unbounded-readout correction axes, then setting the last correction to zero. The proof below uses only the genuine equations.

## 2. An even variable and a second generator

Use real $T\ne0$, to be chosen by the proof, and let
$$
 Z=T(X^2+c),\qquad U=\gamma T^2 X,\qquad U^2=\tau Z+\kappa,
 \qquad \tau=\gamma^2T^3,\quad\kappa=-c\gamma^2T^4 .
$$
Use slots $2i$ for $Z^i$ and $2i+1$ for $UZ^i$. These are linearly independent in $\mathbb R[X]$ by degree, including for negative $T$. Multiplication of two odd slots $j,k$ gives $\tau$ times slot $j+k$ plus $\kappa$ times slot $j+k-2$. All other products use just slot $j+k$. These same polynomial rules can be used formally for arbitrary real $\tau,\kappa$.

For $T^{16}Y$ the slots $32,31,30,29,27$ are $1,0,0,1,\xi$ with $\xi=\Omega T$. The remaining active coefficients are
$$
        P_i T^{16-i}\ (3\le i\le14),\qquad
        Q_i T^{14-i}\ (1\le i\le12).
$$
The four free slots form $\mathcal E=\langle 1,U,Z,Z^2\rangle$. Denote the normalized target after dropping these slots by $Y_*$. Collect the other 24 entries in decreasing slot order from 28 to 3, skipping 27 and 4, followed by $\tau,\kappa$, to form a vector $\theta$ of length 26. The corresponding exponents of $T$ are $w_j=16-i$ or $14-i$, followed by $3,4$. Each is at least two.

## 3. Twelve genuine equations

Use the independent unknowns
$$
 x=(g,r_6,n_4,n_2,n_0,\lambda,s,q,v,r_5,n_1,\xi).
$$
The order matters for the verification in §5. Define
$$
 \begin{aligned}
 d&=-3/2,\qquad e=(1-3v)/2,\qquad z=v+\xi/3-e,\qquad
 h=z-e-vd+2de,\\
 H&=Z^4+Z^3+vUZ^2+zUZ,\qquad L=Z^2+dZ+eU,\\
 g_H&=g-[HL]_8,\quad A=r_6-[HL]_6-g_H,\quad B=r_5-[HL]_5-vg_H,\\
 H_o&=H+\lambda Z^2+((1-d)\lambda+A)Z+((v-e)\lambda+B)U,\\
 T_0&=HL+A LZ+B LU-h\lambda UZ .
 \end{aligned}                                                      \tag{2}
$$
Brackets in this proof denote slots in the new basis. Direct multiplication gives
$$
                   H_o L-T_0-\lambda H\in\mathcal E .               \tag{3}
$$
Let $G$ equal $T_0+g_HH$ with the entries at $4,2,1,0$ replaced by $n_4,n_2,n_1,n_0$. It has entries $g,r_6,r_5$ at $8,6,5$. Compute $F$ of degree at most twenty with zero constant by descending substitution, taking $[F]_k$ to be the current residual $[Y_*-FG]_{k+12}$ for $k=20,\ldots,1$, starting with $F=0$. The pivot is one since $G$ is monic. Set
$$
             W=Y_*-FG,\qquad R=[W]_{12},\qquad W_8=[W]_8-R[T_0]_8.
$$
The first seven equations are the slots of $W-RT_0-W_8H$ at
$$
                        11,10,9,7,6,5,3 .
$$
They give $W\in \langle T_0,H,\mathcal E\rangle$.

Start with $J=T_0+qL,\ D=H+sL$. In the following order remove residual slots of $F-JD-wT_0-w_HH$, starting with $w=w_H=0$. At each step add the current residual coefficient times the indicated increment.

| Slot | Increment |
|---:|---|
| 16 | $J$ gains $H$ |
| 14 | $D$ gains $Z$ |
| 13 | $D$ gains $U$ |
| 12 | $w$ gains $1$ |
| 10 | $J$ gains $Z$ |
| 9 | $J$ gains $U$ |
| 8 | $w_H$ gains $1$ |

Every pivot is one. Slots $20,19,18,17,15$ already agree. Indeed the product of the three leading factors giving the output at drops $2,3,5$ has the entries of $H^3L^2$, because the corrections start at drop four and have no next slot there. These three entries are $3+2d=0$, $3v+2e=1$ and $(3+2d)(3v+2e)+3(z-v)-2de=\xi$ respectively. The lower summand of an odd-odd product cannot affect them. The last five equations are the remaining residual slots
$$
                           11,7,6,5,3 .
$$
They give $F-JD\in\langle T_0,H,\mathcal E\rangle$. Write $f(x,\theta)$ for the twelve left sides, in the order just given. They are polynomials with rational coefficients. [b_cone.py](b_cone.py) computes them with the two-slot odd multiplication rule. Its independent checks use 55 rational specializations in the original polynomial variable $X$, each tested with the proposed $c$ and also at $c=0$. They include direct polynomial division.

**Recovering the six products.** First form $X^2$ and then $Z^2$. Together with $1,X$ they give the whole $\mathcal E$. A third product is
$$
             (Z^2+zU)(Z^2+Z+(v-z)U)=H+z(v-z)U^2 ,
$$
whose last summand is in $\mathcal E$. Thus $H_o$ is available. The fourth product $H_o L$ gives $T_0$ by (3). The fifth is $JD$, giving $F$. The sixth is $FG$. Add $W$ and the four free slots and multiply by $T^{-16}$. This constructs $Y$ exactly for any solution of $f=0$ with the prescribed $\theta$ and with $\xi=\Omega T$. There is no division by $h$ in this construction.

## 4. Existence on the cone

[b_cone_check.py](b_cone_check.py) gives the following certified boxes and real matrices. Write $\eta=315/10000$. For a center $x_0\in\mathbb R^{12}$, a 12 by 26 matrix $L_0$, and an invertible 12 by 12 matrix $D_0$, put
$$
      x=x_0+L_0\theta+w,\qquad
      |\theta_j|\le\eta^{w_j},\qquad |w_i|\le r_i .
$$
Here $w$ in the affine predictor is a twelve-component error, whereas the exponents $w_j$ refer to §2. The certified assertions on this product of boxes are
$$
     1/500 < x_{12}<\eta/9,\qquad
        |(w-D_0 f(x,\theta))_i|< r_i\quad(1\le i\le12),             \tag{4}
$$
with $x_{12}=\xi$ in one-based indexing. Details are given in §5.

Condition (1) implies $\Omega\ne0$. For any $w,\theta$ in these boxes take $T=x_{12}/\Omega$ and let $\theta_*(T)$ be the desired entries of §2 of this actual target, including $\tau,\kappa$. Then
$$
       |(\theta_*(T))_j|\le(M|T|)^{w_j}\le(9x_{12})^{w_j}
                                    \le\eta^{w_j}.
$$
Consequently the continuous map
$$
        (w,\theta)\longmapsto
                (w-D_0 f(x,\theta),\ \theta_*(x_{12}/\Omega))
$$
takes the compact convex box into itself. Brouwer's theorem gives a fixed point, and $D_0$ invertible gives $f(x,\theta)=0$. This simultaneously chooses the scale and solves the actual equations. Applying §3 proves the theorem.

## 5. Reproducing the interval certificate

Run the following commands in this directory with assertions enabled and python-flint.
~~~text
python -B b_cone.py
python -B b_cone_check.py
~~~
See the [replay](b-cone-replay.txt). Only these two files are required. The checker uses 192-bit real balls. It reads twelve fixed rational proposals, applies four Newton steps at $\theta=0$ and takes the ball midpoints for $x_0$. For $J=f_x(x_0,0)$ and $A=f_\theta(x_0,0)$ it takes $D_0=\operatorname{mid}(J^{-1})$ and $L_0=-\operatorname{mid}(D_0 A)$. The derivatives use the linear coefficients of univariate polynomial evaluations. The determinant of $D_0$ is checked away from zero. There is no reliance on the convergence of Newton's method, since the resulting box is checked independently.

The radii $r_i$ are the following integers divided by $10^9$.
~~~text
117963 215312 38832 214374 235263 331675
365658 131387 3731 24986 20079 94540
~~~
Normalize the error coordinates and $\theta$ to $[-1,1]^{38}$, writing their concatenation as $p$. Each intermediate scalar is represented by
$$
             c+a p + p^\top B p+e,\qquad |e|\le r .
$$
For a row or matrix use the sum of absolute entries as its norm. In a product of two such representations keep the constant, linear and quadratic terms by ordinary multiplication. The error bound is
$$
 |c_1|r_2+|c_2|r_1+
 \|a_1\|(\|B_2\|+r_2)+\|a_2\|(\|B_1\|+r_1)
       +(\|B_1\|+r_1)(\|B_2\|+r_2).
$$
It follows by bounding every omitted product on the unit cube. Addition and scalar multiplication use the triangle inequality. At the output first apply $D_0$ to the constant, linear and quadratic parts, subtract the exact error coordinates from the linear term, and symmetrize each quadratic matrix. The sum of these three norms plus the absolute row of $D_0$ times the error bounds gives (4). All operations in these tests are outward enclosures.

The run gives $0.00202136 < x_{12} < 0.00349989$, and each residual bound divided by $r_i$ is less than $0.995662$. The checker compares directly to the required strict bounds in (4). In particular the small rounding margin in $\eta/9$ is retained in ball arithmetic.

This is a sufficient region for a true program. Failure of (1) is not a certificate of an open gap. No regularity of every chosen fixed point is claimed.
