# Dense three-feature comparison near the symmetric null direction

At $S=0$, consider a tied three-feature model whose loss is at most the dense equilateral value. Normalize its Gram null vector $z$ to unit length and orient its columns so that $z_i>0$. If
$$
\max_i z_i^2\le0.40,
$$
then the Gram and biases are equilateral, up to independent column signs and the corresponding dense bias shifts. Thus the equilateral model is globally minimizing over this whole set of null directions. The argument uses a third-order bound on the equal-off row gain and a quadratic gain penalty for unequal off coefficients. [Dense equilateral benchmark](DENSE-FIRST-CAP.md) · [Orientation, bias and Gram bounds](DENSE-TIED-PROFILE.md)

## 1. The row profiles and their global intercept range

Write $w_i=z_i^2$, $s_i=1-w_i$, $p_i=G_{ii}^2/(G^2)_{ii}$ and $D=2-\sum_i p_i$. The dense comparison gives
$$
0\le s_i-p_i,\qquad D=\sum_i(s_i-p_i)<0.000407.
$$
In row $i$ make the off coefficients nonnegative by reflecting their uniforms, normalize the own coefficient to one, and write the score as $X+u(Y-1/2)+v(Z-1/2)+\beta$ with $u\ge v>0$. Use
$$
x=\sqrt{(u^2+v^2)/2},\quad
p=\frac{1}{1+2x^2},\quad
d=u-v,\quad \delta=d^2,\quad
R=\frac{u+v}{2}=\sqrt{x^2-\delta/4},\quad U=2x^2-\delta.
$$
Since $\sum_iw_i=1$, every $w_i$ lies in $[0.2,0.4]$. The efficiency bounds imply $0.599593<p\le0.8$ and $0.353<x<0.579$. The null row inequality yields the row-dependent imbalance bound
$$
d\le
\frac{\sqrt{w_i}}{s_i}
\left(\sqrt{0.4}-\sqrt{s_i-0.4}\right)
\sqrt{\frac{2D}{s_i p_i}}
=d_{\max}(w_i,p_i,D).
$$
Indeed $w_j+w_k=s_i$ and the largest possible $|z_j-z_k|$ under the partner cap $w_j,w_k\le0.4$ occurs at $w_j=0.4$ or $w_k=0.4$. The verifier checks $d_{\max}<x^2$ with $p_i\in[s_i-0.000407,s_i]$. [Efficiency and null-vector bounds](DENSE-SECOND-CAP.md#three-feature-bound-at-every-cap-when-s0)

Let $F$ be the gain obtained by optimizing an independent output amplitude at a given intercept. Put $F_{\rm aff}=1/4+p/12$ and $\beta_0=x^2$, the gain and intercept for the best affine row. The unrectified moments are $C_0=1/3+\beta/2$ and $H_0=(\beta+1/2)^2+1/(12p)$, with $F_{\rm aff}H_0-C_0^2=(p/12)(\beta-\beta_0)^2$. The optimal rectified gain is at least $F_{\rm aff}$. Negative intercepts cannot improve on $\beta=0$ by the dense row monotonicity. For $0\le\beta\le x^2/2$, the extended negative-square moment in Section 5 of [DENSE-TIED-PROFILE.md](DENSE-TIED-PROFILE.md) is at most $(x-\beta)^5/(60x^2)$.

The ratio $(x-\beta)^5/[x^2(x^2-\beta)^2]$ is maximized at one of the two intercept endpoints, because its log derivative has the sign of $2x-5x^2+3\beta$. At the endpoints the ratios are $1/x$ and $4(1-x/2)^5/x$, both decreasing in $x$. For $x\le0.45$ both are less than $4.3$, and for $x\ge0.45$ both are less than $2.5$. In each range their upper bound times $0.74$ is below $5p$. Since $F_{\rm aff}+C_0+M/4<0.74$, the affine deficit $(p/12)(x^2-\beta)^2$ exceeds the correction $M(F_{\rm aff}+C_0+M/4)$ in the completed-square gain formula. Such offsets have gain strictly below $F_{\rm aff}$.

For $\beta\ge x^2/2$, the reflected threshold $R-\beta$ is less than one and $d/2<\beta$ by the verified bound $d_{\max}<x^2$. Hence the negative square and own mixed moments are exactly $M$ and $M/2$, where $M=(R-\beta)_+^5/(30U)$. In particular
$$
F(p,\delta,\beta)=\frac{(C_0+M/2)^2}{H_0-M}.
$$
The gain premium over $C_0^2/H_0$ is the integral of $r+r^2$ in $M$, with $r=(C_0+M/2)/(H_0-M)$. At fixed $M$, $r$ decreases with $\beta\ge0$. Its derivative has numerator $\tfrac12H_0-H_0'C_0-(1+H_0')M/2$, whose first two terms have sum $-\tfrac12(\beta+1/2)^2-(\beta+1/2)/6+1/(24p)<0$. The upper limit $M$ also decreases with $\beta$. As the affine gain decreases for $\beta\ge\beta_0$, this puts every optimal intercept in $(x^2/2,x^2]$ throughout the range of $p,\delta$ under consideration.

## 2. Loss of gain from off imbalance

On the preceding intercept range $T=R-\beta>0$. At fixed $p,\beta$,
$$
-\partial_\delta M=\frac{T^4}{30U}\left(\frac5{8R}-\frac{T}{U}\right).
$$
This expression increases with $T$ while $T<U/(2R)$, which holds since $\beta>d/2>\delta/(4R)$ for $d>0$, using $R>d/2$. At $d=0$ it follows from $\beta>0$. For a lower bound it is enough to take $\beta=\beta_0=x^2$. The verifier checks $R>x^2$ on the relevant parameter range. Using $5U-8RT=2x^2+8Rx^2-3\delta$ at this intercept gives the exact derivative
$$
-\partial_\delta M=\frac{T^4(2x^2+8Rx^2-3\delta)}{240R U^2}.
$$
Moreover $\partial_M F=r+r^2\ge p+p^2$ for $\beta\le\beta_0$, since $C_0/H_0$ is decreasing in $\beta$ and equals $p$ at $\beta_0$. Define
$$
k(w)=\frac{w}{2(1-w)^3},\qquad c_*=0.000085,\qquad c_i=\frac{c_*}{k(w_i)}.
$$
In each $w_i$ cell the verifier encloses $k(w_i)(p+p^2)(-\partial_\delta M)$ at $\beta_0$, for $p_i\in[s_i-0.000407,s_i]$ and $0\le\delta\le d_{\max}^2$. The lower bound is strictly greater than $c_*$. For the intercept optimizing the unequal row, integrate $-\partial_\delta F>c_i$ from zero to its actual $\delta$ at that fixed intercept. With $A(p)=\max_\beta F(p,0,\beta)$, this proves that the best unequal-row gain is at most
$$
A(p)-c_i d^2.
$$

## 3. A tangent bound for the equal-off profile

Set $p_0=2/3$, $q=\beta-x^2$, and $g=A-F_{\rm aff}$ after profiling $q$. For the equal row let $\Phi=C'H-H'C/2$, with the prime denoting the intercept derivative and $C=C_0+M/2$, $H=H_0-M$. The sign of $\Phi$ determines the gain derivative. In terms of $q$,
$$
\Phi=-q/12-M(1+\beta+1/2)/2+M'(H_0+C_0)/2-MM'/4 .
$$
On the global intercept range from Section 1, using $M=(x-\beta)^5/(60x^2)$, differentiation gives
$$
\Phi'\le -1/12+M''(H_0+C_0)/2<0 .
$$
Indeed $M''(H_0+C_0)$ decreases with $\beta$ for $0.062\le\beta\le x^2$. With $\mu=\beta+1/2$, the log derivative of $H_0+C_0$ is at most $1/\mu+1/(\mu+1/2)<3$, while the log derivative of $M''$ is $-3/(x-\beta)<-3$. At $\beta=0.062$ we have $M''\le(0.579-0.062)^3/(3\cdot0.579^2)$ and $H_0+C_0<0.83$, which give the strict sign. The global optimum satisfies $\Phi=0$ in the interval interior, since the gain at $x^2/2$ is below the affine gain and $\Phi(\beta_0)<0$. Each verified root bracket therefore contains the unique global profile intercept. The profile is smooth there by the nonzero derivative of $\Phi$.

For the derivative certificate, the unprofiled excess gain is
$$
f(x,q)=\frac{M(F_{\rm aff}+C_0)+M^2/4-(p/12)q^2}{H_0-M}.
$$
At the maximizing $q(x)$ let $\rho=f_{xq}/f_{qq}$. The first three derivatives of $G(x)=f(x,q(x))$ are
$$
G'=f_x,\qquad G''=f_{xx}-f_{xq}\rho,\qquad
G'''=f_{xxx}-3f_{xxq}\rho+3f_{xqq}\rho^2-f_{qqq}\rho^3 .
$$
The companion verifier encloses these derivatives using the bivariate Taylor coefficients of $f(x,q)$ through degree three and combines them by the chain rule with $x(p)^2=(1/p-1)/2$. It checks $A'(p_0)>1/12$, $A''(p_0)<0$, $A'''(p)\ge-0.042$ on $[0.599593,p_0]$ and $A'''(p)\le-0.038$ on $[p_0,0.8]$. Consequently with $K=A'(p_0)$, $L_3=0.042$ and $R_3=0.038$, Taylor's formula gives
$$
A(p)\le A(p_0)+K(p-p_0)+Q(p_0-p),\qquad
Q(t)=\frac{L_3(t_+)^3-R_3((-t)_+)^3}{6}.
$$
From the repository root run

~~~text
node NeuralNetworkResearch/MAIS-O4/verify_dense_near_balanced.cjs
~~~

The verifier uses the repository's outward interval arithmetic and encloses the root of $\Phi$ in each cell. It also checks the rational constants in the row and null-vector comparisons.

## 4. Summing the bounds

The same null row inequality gives
$$
d_i \ge d_i^0 - \sqrt{\frac{2(s_i-p_i)}{s_i p_i}},\qquad
d_i^0=\frac{z_i}{s_i}|z_j-z_k| .
$$
Since $(z_j+z_k)^2\le2s_i$, we have $c_i(d_i^0)^2\ge c_*(w_j-w_k)^2$. Also $c_i\le c_{\max}=c_*/k(0.2)$ because $k$ is increasing. Young's inequality gives
$$
\sum_i c_i d_i^2\ge
3(0.96)c_*\sum_i(s_i-p_0)^2
-\frac{48c_{\max}D}{0.6\cdot0.599593}.
$$
Here we used $d_i^0\le d_i+\sqrt{2(s_i-p_i)/(s_i p_i)}$ and $\sum_i s_i=2$. To sum the cubic remainders, put $t_i=p_0-s_i=w_i-1/3$, so $\sum_i t_i=0$. The argument $p_0-p_i$ differs from $t_i$ by $s_i-p_i\le D$. Since the arguments have absolute value less than $0.134$, the derivative $Q'$ on their connecting intervals is less than $0.0004$.

If exactly one $t_i$ is positive, call it $T$ and write the other two as $-h_1,-h_2$ with $h_1+h_2=T$. Then $h_1^3+h_2^3\ge T^3/4$ and $\sum_i t_i^2\ge3T^2/2$, so the sum of $Q(t_i)$ is at most $(L_3-R_3/4)T\sum_i t_i^2/9$. Here $T\le0.4-1/3$. If two $t_i$ are positive, write the negative one as $-T$. The positive cubes sum to at most $T^3$, again $\sum_i t_i^2\ge3T^2/2$, and the cubic sum is at most $(L_3-R_3)T\sum_i t_i^2/9$ with $T\le1/3-0.2$. It follows that $\sum_i Q(p_0-p_i)\le C\sum_i t_i^2+0.0004D$ with $C=0.000241$.

The actual gains of tied rows are bounded above by their independently profiled gains. Combining the estimates bounds the total excess gain above $3A(p_0)$ by
$$
\left(C-3(0.96)c_*\right)\sum_i(s_i-p_0)^2
+\left(-K+0.0004+\frac{48c_{\max}}{0.6\cdot0.599593}\right)D .
$$
Both coefficients are strictly negative. The only competitive case is $D=0$ and $s_i=p_0$ for every $i$. The null row inequality then forces $u=v=1/2$ in every row. Equality in the gain bound fixes the common intercept and amplitude at the equilateral row optimum. This proves the claim on the stated null-direction band.
