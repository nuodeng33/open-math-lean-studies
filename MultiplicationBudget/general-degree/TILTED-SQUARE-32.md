# Angular intersection count for a small linear term

Use the six-product rows and labels of [SQUARE-ZERO-32](SQUARE-ZERO-32.md)
at a center $(Q^4+A Q^2+B Q+D)^2$. Define
$$
 Y=y-Aw/2,\qquad Z=z-Ax/2,\qquad V=D-A^2/4,\qquad
 \delta=|B|/A^{3/2}.
$$
Assume $A>0$, $|V|/A^2\ge v_0>0$ and $\delta>0$ sufficiently small.
This note treats the roots at $|t|\to\infty$ for which $J=j/t$
has a finite limit for each fixed center and labels. It excludes
the smaller t scales at $|j/t|\to\infty$.

**Result.** For $D>0$, $P(a)=a^4+Aa^2+Ba+D$ strictly positive and
general labels missed by the zero first layer, the angular count
is either 0 or $+2$. After reversing $B,b,w,y$ together if necessary
so that $w>0$, the latter requires
$$
             BZ<0,\qquad
             |Z|\ \ge\ (1-O(\delta))\frac{V^4Y}{8|B|^5}.             \tag{1}
$$
Here $Y>0$. The bound is uniform even for $V/A^2$ unbounded.
Section 5 exhibits the two positive contributions with bounded z.
This is a limitation of this signed-count argument alone.

## 1. Angular variables

Divide the original $j,H,r$ by $t,t^2,t$ respectively. Use $J,H,r$
for the new angular variables. Put $v=\nu$ and $m=A+2J^2$. The
principal equations are
$$
 \begin{aligned}
 Hr&=2Jm+B,\qquad Hv=A+6J^2-r^2,\\
 \beta&=-H(H+4Jr+Hv+2r^2),\\
 \theta&=-6HJ-4Hr-4J(Hv+r^2)-3Hvr-2r^3,\qquad
 0=r\theta-v\beta .
 \end{aligned}
$$
The branch at $B=0$ is $H=-m,\ r=-2J,\ v=-1$. The determinant of
the three equations in $H,r,v$, taking the last one first and the
others left minus right, is $m^3$. Near infinity put $p=1/J$ and
replace $(J,A,B,H,r)$ by $(1,Ap^2,Bp^3,Hp^2,rp)$.
The pivot tends to 8 there. For $A=1$ the implicit function theorem
on this compact parameter line gives an analytic branch for all J,
uniformly at small B. In particular v stays away from zero.

Use rows 1,3,4,2 of (9) of [NEGATIVE-A-32](NEGATIVE-A-32.md),
**dividing row four by the original r**. Its principal form is
$U_*-(\theta/v)n$ by the angular equation. This extends at $r=0$.
Use powers $t^4,t^5,t^6,t^7$ to divide the resulting rows,
and $t^3,t^2$ to divide $C=f^3,M=fd$. Take the leading terms.
Eliminate M by row one, with pivot $-2Hv<0$. Write the three
remaining affine rows as
$$
       g_c C+g_0,\qquad b_c C+b_0,\qquad l_c C+l_0 .
$$
The [check](tilted_square32.py) obtains the expressions directly
from the raw seven equations of [square_zero32.py](square_zero32.py)
by taking highest weights. It uses implicit differentiation, including
$$
 (H_B,r_B,v_B)\big|_{B=0}
  =\left(-2J/m,(2J^2-A)/m^2,2J(3A-2J^2)/m^3\right).
$$
At bounded J the coefficients are
$$
\begin{aligned}
 b_c&=B+O(B^2),&
 g_c&=B^2\xi+O(B^3),\\
 \xi&=\frac{2(2J^2-3A)(A^2-16AJ^2-4J^4)}{m^5},\\
 g_0&=Y+B\frac{J(3A+2J^2)w-2Ax}{m^2}+O(B^2),\\
 b_0&=Z+B\frac{J(4(A+J^2)x-J(5A+6J^2)w)}{m^2}+O(B^2),\\
 l_c&=2V+O(B),&
 l_0&=\frac{V(-(A+6J^2)w+4Jx)}{2m}+O(B).
\end{aligned}                                                       \tag{2}
$$
Bounds on linear forms here are coefficientwise. The 1,3 pivot can
change sign, but the 1,4 pivot after dividing by r has sign B, since
its determinant is $2Hv b_c$. Use this pair and set
$$
                g=g_0-g_c b_0/b_c,\qquad
                L=l_0-l_c b_0/b_c .                                 \tag{3}
$$
Here g denotes a residual, distinct from the original gate parameter.

## 2. Uniformity at the reciprocal endpoint

The weights of $(g_c,g_0,b_c,b_0,l_c,l_0)$ in (2) are
$(2,5,3,6,4,7)$ respectively, with weights
$(2,3,4,3,4,5,6)$ on $(A,B,D,w,x,Y,Z)$.
For example $b_c(J,A,B)=p^{-3}b_c(1,Ap^2,Bp^3)$.
The derivative one in its expansion holds for all A near zero.
Thus $b_c/B=1+O(Bp^3)$ at $p=0$ and is nonzero uniformly.
By the same substitution the remaining expressions satisfy
$$
\begin{aligned}
 g_c&=B^2p^4(-1/2+O(p^2)),\\
 g_0&=Y+B\big((p/2+O(p^3))w+O(p^4)x\big),\\
 b_0&=Z+B\big((-3/2+O(p^2))w+(p+O(p^3))x\big),\\
 l_c&=2V+4B/p+O(Bp),\\
 l_0&=-2Bw/p+O(1)(|w|+|x|).
\end{aligned}
$$
For the last two lines the B derivatives of the normalized
functions at $J=1,A=V=0$ are $4,2(x-w)$ respectively. The
terms at $B=0$ are bounded in original coordinates by (2).
It follows that
$$
 \begin{aligned}
 g&=Y+B(g_w w+g_x x+g_Z Z),\qquad
       g_Z=p^4(1/2+O(p^2)),\\
 B L&=-2VZ-4BJ(Z-Bw)+B\mathcal E(J,B;w,x,Z).
 \end{aligned}                                                      \tag{4}
$$
In particular the apparent pole of g is removable, while L has a
genuine pole if $Z\ne Bw$. To see the joint analyticity of
$\mathcal E$, subtract the displayed pole of $BL$ at $p=0$ and
then its value $-2VZ$ at $B=0$. The remaining analytic function
is divisible by B.

The coefficients $g_i$ and those of the linear form $\mathcal E$
are jointly analytic in B and in the two charts of the real
projective J line. The $g_i$ are independent of V. Every error
estimate on the last two rows above at bounded V extends with
a factor $1+|V|$ because these rows are affine in V. In particular
for $A=1$ the J derivatives of the $g_i$ are $O((1+J^2)^{-1})$,
and those of the coefficients of $\mathcal E$ are
$O((1+|V|)/(1+J^2))$.

## 3. Which signs occur

Let $j_c(t)$ be the unique real zero of $4j^3+(2At^2+3)j+Bt^3$.
Use positive sections $s=j-j_c(t)$. As $|t|\to\infty$,
$j_c(t)/t=J_c+O(t^{-2})$, where $2J_c(A+2J_c^2)+B=0$.
For each simple zero of g with $J\ne J_c$ there is a unique
real root on the large sections with $j/t\to J$. Indeed
$J=J_c+s/t+O(t^{-2})$, so J decreases with t near this root.
The homogeneous equations, with analytic lower terms of order
$t^{-2}$, give the assertion by the implicit function theorem.
For general labels g has simple roots, misses $J_c$, and has
no root at infinity since $Y\ne0$. Varying Y changes only its
constant term and $w\ne0$ ensures it is nonconstant by (4).

Take the three-row determinant in columns $C,M,1$ of the original
rows 1,3,4/r. Its angular form after division by $t^{10}$ is
$-2Hv b_c g$. At a root the remaining row has leading form $t^7L$.
Thus the sum of the section signs weighted by t at these angles is
$$
            S_{\rm ang}=\sum_{g(J)=0}
                      \operatorname{sgn}\big(B g'(J)L(J)\big).        \tag{5}
$$
This convention agrees with the original fourth row where its
multiplier $K_{13}/r$ is positive. The unweighted sum has the additional
factor $\operatorname{sgn}(J-J_c)$.

## 4. A single threshold after failure of the zero first layer

Under the positivity assumption on P, the average L of (1) of
SQUARE-ZERO-32 is positive for every $q>0$. On the first interval
of positive discriminant the two real a branches meet at its upper
endpoint. For $bw<0$ the two values of $y/w$ in (6) there on the
escaping end both approach $-\infty$. On the bounded end the larger
limit is $A+(x/w)^2+\sqrt{P(x/w)}$. The values coincide at the
meeting point. The case $bw>0$ is already covered in that note.
Hence failure of the zero first layer for general labels requires
$$
              Y/w>A/2+(x/w)^2+\sqrt{P(x/w)} .
$$
For the full equations replace $(B,b,w,y,t)$ simultaneously by
$(-B,-b,-w,-y,-t)$ if necessary to take $w>0$. This keeps $j$
and all scaled labels unchanged. In particular $J$ changes sign,
$g$ changes sign, $L$ changes sign and the count (5) is preserved.
The zero-layer test is unchanged by $a\mapsto-a$ in its equations.
Thus $Y>0$.

By homogeneity we may set $A=1$, dividing B by $A^{3/2}$, V by $A^2$
and $w,x,Y,Z$ by $A^{3/2},A^2,A^{5/2},A^3$ respectively. The ratio
$B^5 Z/(V^4Y)$ is unchanged, and now $|w|+|x|\le cY$ with an absolute c.
If g has a root then (4) implies $|Z|\ge c'Y/|B|$ for some $c'>0$.
Put $S=B L/Z$. Then
$$
  S=-2V-4BJ(1-Bw/Z)+O(B(1+|V|)),\qquad
  S'=-4B(1-Bw/Z)+O(B(1+|V|)/(1+J^2)).
$$
All zeros must have $J=-V/(2B)(1+O(|B|))$ since $|V|\ge v_0$.
The derivative has sign opposite B on this whole interval and the far
ends have opposite signs. Thus L has a unique zero $J_*$ and
$$
            \frac{g(J_*)}{Y}=1+O(|B|)+
                      \frac{8B^5Z}{V^4Y}(1+O(|B|)).                \tag{6}
$$
All constants may depend on $v_0$. The exceptional event $g(J_*)=0$
is avoided by varying Y. Since g is positive at both ends, summing
its sign changes on the two sides of $J_*$ gives the exact rule
$$
 S_{\rm ang}=
 \begin{cases}
    0,&g(J_*)>0,\\
    2,&g(J_*)<0 .
 \end{cases}
$$
In the second case $BZ<0$ by (6), so $B L'(J_*)>0$ as required
for the plus sign. When g has no root the sum is zero directly.
Undoing the normalization yields (1).

In particular let $A\downarrow0$ with D in a compact positive interval.
Then $P(a)$ is uniformly positive, for example by
$P(a)\ge D-B^2/(4A)$. Hence the necessary inequality gives
$|w|=O(|Y|)$ and $|x|^2\le |wY|$. It follows in the original
coordinates, whenever the angular count is $+2$, that
$$
 |w|+|x|+|y|=O(|B|^5 |z|),\qquad Z=z(1+O(A|B|^5)).
$$
Indeed (1) bounds $|Y|$ in terms of $|Z|$, so the correction
$Ax/2$ can be absorbed. This statement does not require z to stay
away from zero.

## 5. An explicit two-tail example

Let $A=1,\ D=5/4,\ B=\epsilon>0$ small. Fix
$$
 b=-\epsilon,\qquad c=1,\qquad w=\epsilon^5,\qquad
 x=0,\qquad y=5w,\qquad z=-9 .
$$
Then $Y=9\epsilon^5/2,\ Z=-9$. On bounded J sets $g/\epsilon$
tends to $9\xi$. There are four simple real zeros of $\xi$,
and $B L/Z\to-2$ there, so their signed contributions cancel.
On the scale $J=\lambda/\epsilon$ for nonzero $\lambda$,
$$
                g/Y\to1-\lambda^{-4},\qquad B L/Z\to-2-4\lambda .
$$
Thus $\lambda\to\pm1$ gives two simple real roots, each contributing
$+1$ to (5). The convergence is locally analytic. No other roots
can occur as $|J|\to\infty$ since from (4) a zero with $p\to0$
must satisfy $p^4/\epsilon^4\to1$. The unweighted sum is zero.
Indeed the finite roots on each side cancel and the two far signs
acquire opposite factors. These signs persist on open label
neighborhoods for every sufficiently small fixed $\epsilon$.

The zero first layer is genuinely absent here. In the notation of
SQUARE-ZERO-32 §2 one has $|w-\epsilon q|\ge\sqrt6 q$, so
$0<q\le w/(\sqrt6+\epsilon)$, $a<0$ and $|T|\le w$.
For $0<\epsilon<1/2$ this gives $q<1/50$, and the averaged quartic
satisfies $0<L<(a^2+2)^2$. On the $T\ge0$ branch
$|a|=2(q+3q^2/8)/(w-\epsilon q+T)\le 2(1+3/400)/\sqrt6<0.83$.
Formula (6) there therefore gives
$y/w\le 1+\epsilon q^2/(4w)+2a^2+q/2+2<5$.
For $T<0$ the last term in (6) divided by w is at most 2,
giving the same contradiction. This also rules out $T=0$ by its
second equation in (5).

Run `python -B tilted_square32.py` next to `square_zero32.py`
with SymPy and python-flint. See the [replay](tilted-square32-replay.txt).
The root-continuation and sign arguments are classical.
