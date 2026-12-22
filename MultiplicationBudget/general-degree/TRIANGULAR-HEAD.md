# A common triangular head and the normalized derivative

Let $(r,n)=(32,44)$ or $(44,56)$, and let $K_r,K_n$ be the real full same-degree closures. Use monic coordinates and write $y_j=[X^{n-j}]Y$ for descending coefficients, including $y_0=1$. Write $x_j$ at degree $r$ in the same convention.

Suppose that for every monic $Y$ one can choose a monic $x$ of degree $r$ satisfying
$$
 x_j=\sum_{i=0}^j m_{ji} y_i\quad (1\le j\le3),
       \qquad d_j=m_{jj}\ne0,
       \qquad x\in K_r\ \Longrightarrow\ Y\in K_n .                  \tag{1}
$$
The first three rows $m$ are fixed. Beyond that, the choice may depend arbitrarily on $Y$. This is a restriction on comparison constructions. Assumption (1) is not known for a transmitting family of actual programs. For example, it would hold if the pure preimages in a rank-one moment comparison could all be chosen with these common triangular rows. No bound on translation order or cost is imposed.

**Theorem.** Either $K_n=\Pi_n$, or the first three rows agree with those of the normalized twelfth derivative, up to a fixed invertible affine input change on $x$ and the one free scalar $h$ displayed below. In detail put
$$
       D_j=\frac{\binom rj}{\binom nj}.
$$
After a fixed recentering and dilation on the lower polynomial the only possible rows in the second case are
$$
 x_1=D_1y_1,\qquad
 x_2=D_2y_2+h,\qquad
 x_3=D_3y_3+(r-2)h\,y_1/n .                                       \tag{2}
$$
These are exactly the rows with third centered coefficient $\beta(x)=D_3\beta(Y)$ after the fixed changes.

## 1. Proof by a signed dilation

By the same lower transformations we can assume $x_1=D_1 y_1$. Write the two remaining rows as
$$
 x_2=d_2 y_2+b y_1+h,\qquad
 x_3=d_3 y_3+e y_2+f y_1+g .
$$
Take a centered monic $Y$ with second and third coefficients $\alpha,\beta$ nonzero, and form $Y_{u,s}=s^nY((X+u)/s)$ for $s\ne0$. Its first three entries are
$$
 nu,\quad \binom n2 u^2+\alpha s^2,\quad
      \binom n3u^3+(n-2)\alpha s^2u+\beta s^3 .
$$
Using the centered coefficient at degree $r-3$ yields
$$
 \beta(x)=P(u)+(Lu+e)\alpha s^2+d_3\beta s^3,
$$
where
$$
\begin{aligned}
 P(u)&=Cu^3+
       \left(e\binom n2-(r-2)bn\right)u^2+
        (fn-(r-2)h)u+g,\\
 C&=\binom n3 d_3-(r-2)\binom n2 d_2
                    +r(r-1)(r-2)/3,\\
 L&=(n-2)d_3-(r-2)d_2 .
\end{aligned}
$$
If $P\not\equiv0$, fix $u$ with $P(u)\ne0$. The cubic in $s$ has a nonzero real root. If $P=0$ and $Lu+e\not\equiv0$, fix $u$ with $Lu+e\ne0$ and take $s=-\alpha(Lu+e)/(d_3\beta)$. In either case the selected $x$ belongs to $K_r$ by [THIRD-DROP](THIRD-DROP.md) independently of every remaining coefficient. Assumption (1) and the affine symmetry now give $Y\in K_n$. By density this suffices for all degrees through $n$.

The remaining identities $C=L=e=0$ first give $d_2=D_2$ and $d_3=D_3$, then $P=0$ gives $b=g=0$ and $fn=(r-2)h$. This proves (2).

The argument needs (1) on the selected transformed targets. Merely assuming (1) on an unspecified dense set is insufficient for this exact crossing argument, since those targets may lie on an excluded hypersurface.

## 2. Higher diagonal rows

Suppose all the rows are given by a fixed invertible upper triangular matrix in ascending order, so each descending row depends only on itself and earlier rows. Apply (2) to normalize the first three diagonal entries. Set $d_0=1$ and
$$
    f_j=d_j/D_j,\qquad
    c_j=\sum_{i=0}^j(-1)^{j-i}\binom ji f_i .
$$
Here $f_0=f_1=f_2=f_3=1$. A further necessary condition for a receiving gap is
$$
                  c_5=c_7=0 .                                     \tag{3}
$$
More generally the monic profile
$$
                   W=X^r+\sum_{j=4}^r\binom rj c_j X^{r-j}
$$
must fail to be interior in $K_r$. In particular the active coefficients of $W$ cannot have exactly one nonzero member, by [ALL-LINES](ALL-LINES.md).

For the proof choose a centered $Y$ with $\beta\ne0$. First translate to $Y(X+u)$ and **then** apply an arbitrarily large monic dilation $t^nY(X/t+u)$. Apply the lower matrix and undo that dilation at degree $r$. The matrices in the scaled variables tend to the diagonal $d_j$ as $t\to\infty$. Thus it is enough to show that for some fixed $u$ the diagonal image $z(u)$ of $Y(X+u)$ is interior. In that case the finite-$t$ preimages belong to $K_r$, forcing $Y\in K_n$.

Center $z(u)$ by $X\mapsto X-u$ and divide its $j$th descending coefficient by $u^j$. As $u\to+\infty$ the result is
$$
  \sum_{i=0}^j \binom{r-i}{j-i}(-1)^{j-i}d_i\binom ni
     + O_Y(u^{-2})=\binom rj c_j+O_Y(u^{-2}).
$$
There is no order $u^{-1}$ because $Y$ is centered. The normalized third drop is exactly $D_3\beta/u^3$. This proves the claim about the profile by compact perturbation. If $c_5\ne0$ the profile is interior by [THIRD-DROP](THIRD-DROP.md). If $c_5=0$ and $c_7\ne0$, the normalized seventh drop tends to a nonzero constant and the normalized fifth drop is $O_Y(u^{-2})$. Hence the second inequality of [SEVENTH-DROP §1](SEVENTH-DROP.md) holds for all sufficiently large $u$ because $u^{-4}=o(u^{-3})$. The first inequality also holds, with bounded $R$. These are interior regular images. This gives (3).

The same proof works if there is a fixed full diagonal with uniformly bounded variable off-diagonal coefficients, since the limit at each fixed $u$ remains uniform. In this variant the first three rows can either be fixed as in §1, or one can assume the first three *diagonal* entries already have their normalized derivative values.

## 3. A real obstruction to implementing the exact derivative with common registers

The remaining diagonal choice $f_j=1$ for every $j$ is the map $Y\mapsto (r!/n!)Y^{(12)}$ and commutes with translations. Its monic inverse image at $x$ consists of one polynomial plus arbitrary terms in $\Pi_{11}$. The preceding argument has no leverage on this choice. One cannot implement its generic inverse-image claim by keeping the first four spaces of an actual lower program in the standard adjacent histories.

Indeed use the centered monic prefix
$$
 H=X^8+uX^6+vX^5+\cdots,\qquad
 L=X^4+dX^2+eX,\qquad T=HL,\qquad
 V=\langle1,X,X^2,X^4,H,T\rangle .
$$
For the lower 44 and upper 56 history 39, respectively, the two centered heads at drops two and three are
$$
 a=(4u+3d,4v+3e),\qquad b=(5u+4d,5v+4e).
$$
At lower 32 in B or C and upper 44 they are
$$
 a=(3u+2d,3v+2e),\qquad b=(4u+3d,4v+3e).
$$
At lower 32 in A replace $a$ by
$(2u+2d+2p,2v+2e+2q)$, where the extra quartic is $X^4+pX^2+qX$. These formulas follow by reading the two drops of the products in [POLAR-LIFT](POLAR-LIFT.md) and [CUBIC-LINE](CUBIC-LINE.md). Shifts of the principal operands first contribute at drop four. Lower readouts cannot affect these entries.

Even allowing an independent affine change of variable before reusing the prefix requires, for some $\lambda\ne0$, the two equations
$$
            \lambda^2 a_2=D_2 b_2,\qquad
            \lambda^3 a_3=D_3 b_3 .
$$
Their elimination gives the polynomial constraint
$$
              D_2^3 b_2^3 a_3^2 - D_3^2 b_3^2 a_2^3=0 .
$$
This is nonzero on a dense open subset of each lower parameter space, since the two linear forms at each drop are independent. Each centered lower chart is square. Its sublocus satisfying this nontrivial equation therefore has image in a proper algebraic subset of the lower targets. The same is true after finite union, including charts with lower-dimensional images. Generic lower targets have no such inverse. This conclusion concerns actual programs with the indicated common prefix. It does not exclude other programs for the higher polynomial. At degree 56 the conclusion for history 39 also covers a literal extension of a general seven-product program by one multiplication. Its available degrees are $0,1,2,4,8,12,20,24,44$, so reaching 56 in one product forces a 44 times a 12, with the same head formulas.

Thus the normalized derivative is an algebraically precise exceptional direction in the head test. A proof of its real ascent property would require additional information beyond an unchanged lower inverse.
