# U51：从逆伸缩曲率到 Wigner–Yanase 斜信息的严格标量切线

**范围。** 经典证明，非 Lean，不依赖 U49 的端点邻域。设 $3\le q\le4$（上界 $p=2q/(q-1)$，即 $8/3\le p\le3$）。保留 U04 的投影及记号，但用 $q$ 表示其中的 $t$，$\kappa=q-1$。对半正定 $R$ 和正交投影 $P$ 定义
$$
 \mathcal W(R)=\tfrac12\|[R^{q/2},P]\|_F^2
 =\operatorname{tr}P R^q-\operatorname{tr}(P R^{q/2}P)^2 .
$$
即对 $R^q$ 与 $P$ 的 Wigner–Yanase skew information；这里不是 U43 的谱耦合总质量 $W$。

**核桥。** 对每个 $r\in(0,1)$，存在只依赖 $q,r$ 的系数 $c>0,\ d\ge0$，使一切尺寸和投影下
$$
 \mathcal D_q(R)\ \ge\ c\,\mathcal C(R)+d\,\mathcal W(R).                 \tag{1}
$$
右侧对谱仅有两个正值且小大比为 $r$ 的矩阵取等。$3<q<4$ 时 $0<c<2,\ d>0$，且只要有一对不同比例的耦合谱值（包括零与正谱），即严格。$q=3$ 取 $(c,d)=(2,0)$，$q=4$ 取 $(2,1)$，两端均恒等。

**上界后果。** 设 $3<q\le4$，$A=(TT^*/\gamma)^{1/(q-1)},\ B=S^{1/(q-1)}$ 为 [U04](U04-three-column-curvature.md) 的严格全局极值，$r=\lambda_{\min}(B)/\lambda_{\max}(B)$，$\Delta=\mathcal C(A)-\mathcal C(B)>0$。若有三条独立的标量列外积，则
$$
 \boxed{\quad\mathcal W(A)\ \le\ \mathcal W(B)-(c/d)\Delta
                   \ <\ \mathcal W(B).\quad}                          \tag{2}
$$
若为 [U07](U07-two-column-curvature.md) 的两列极值，置 $m=g_{\rm mis}/S_{12}$（分子为 U07 的 $g$），有
$$
 \mathcal W(A)-\mathcal W(B)\ \le\ (2m^2-c)\Delta/d .                  \tag{3}
$$
这些是必要条件，尚不能推出整个指数段的比较。

## 1. 化为双曲函数的凸性

在 $R$ 的谱基，三个量都是对 $x>y\ge0$ 逐项乘以 $\|E_xPE_y\|_F^2$ 再求和；三个核依次为
$$
 L_q(x,y)=q(x^q+y^q)-(x+y)(x^q-y^q)/(x-y),\quad
 C=(x-y)(x^{q-1}-y^{q-1}),\quad W=(x^{q/2}-y^{q/2})^2.
$$
同谱时全零。先取 $x>y>0$，写 $z=\tfrac12\log(x/y)>0,\ e=q-3$。除以 $W$ 并约去同次因子，直接整理得
$$
 C/W=1-T,\qquad (L_q-2C)/W=e+F,
 \qquad
 T=\frac{\cosh((q-2)z)-1}{\cosh(qz)-1},\qquad
 F=\frac{e-\sinh(ez)/\sinh z}{\cosh(qz)-1}.
$$
亦即
$$
              T=\frac{\cosh((1+e)z)-1}{\cosh((3+e)z)-1}.              \tag{4}
$$
$y=0$ 对应 $z\to\infty$，此时 $T=F=0$；$z\downarrow0$ 时 $T\to((q-2)/q)^2,\ F\to e(1-e^2)/(3q^2)$。$e=0,1$ 时 $F$ 恒零。这也直接给出两端恒等式。

## 2. 相邻增量的 Wronskian

现取 $0<e<1$。令 $f(u,z)=\sinh(uz)/u$，$u=0$ 时取 $z$，并设
$$
 U=e(f(1,z)-f(e,z)),\quad
 V=(2+e)(f(2+e,z)-f(1,z)),\quad
 J=(4+e)(f(4+e,z)-f(2+e,z)).
$$
这是四个相邻节点的三个正增量，乘了正常数。按列放置函数、按行放置从零阶起的导数，$(U,V,J)$ 的三阶 Wronskian 严格正；任意按序挑两列的二阶 Wronskian 亦严格正。

证明如下。$f(u,z)=\sum_{n\ge0}u^{2n}z^{2n+1}/(2n+1)!$。对每个相邻区间 $[a,b]$，幂的增量为 $\int_{a^2}^{b^2} n t^{n-1}\,dt$（$n\ge1$）。取递增的二或三个 $n$ 及按序的相邻区间，增量阵行列式由多线性等于严格递增正节点上的幂行列式之正积分。二阶符号直接；三阶抽出最小幂后只需 $1,t^i,t^j$，$0<i<j$，由 $u\mapsto u^{j/i}$ 严格凸得到。另一方面，按递增 $n$ 选取二或三个单项式 $z^{2n+1}/(2n+1)!$ 的 Wronskian 也是严格正的：抽去正因子后就是指数的 Vandermonde。有限截断用 Cauchy–Binet，全级数及所需导数在紧集正常收敛，且任一足长截断已有固定正项。故严格性保持。

把 $T,F$ 的分子分母同乘 $\sinh z$，利用双曲加法可得
$$
     k=\tfrac12\big(J+2V/(2+e)\big)>0,\quad
     T=\frac{U+V}{2k},\qquad F=\frac Uk .
$$
由两列的符号，$T,F,2T-F=V/k$ 对 $z$ 均严格递减且导数不为零。故将 $F$ 看作 $T$ 的函数，有 $0<F_T'<2$。又三列 $U,(U+V)/2,k$ 的 Wronskian 严格正；逐列同除 $k$ 后是正数乘 $1/k^3$，即
$$
 F_z'T_z''-T_z'F_z''=-(T_z')^3 F_{TT}''>0.
$$
因此 $F_{TT}''>0$。由连续端点，这条曲线在闭区间上也严格凸。

## 3. 相切和两侧极值

取 $z_0=-\tfrac12\log r,\ T_0=T(z_0)$，$\lambda=F_T'(T_0)$。由 $F(T)\ge F(T_0)+\lambda(T-T_0)$ 得 (1)，其中
$$
       c=2-\lambda,\qquad d=e+F(T_0)+(1-T_0)\lambda .
$$
异谱时只在 $T=T_0$ 取等，包括 $y=0$ 的端点核由连续性及严格凸性处理。对固定 $0<r<1$，$q$ 趋 3 或 4 时 $\lambda\to0$，因为 $F,F_z'$ 趋零，而 $T_z'$ 在两个端点仍非零（$a\mapsto a\coth(az/2)$ 在正半轴严格增）。故系数连续趋于上述端点值，不需在 $d=0$ 时作除法。

$B$ 是二阶正定矩阵且有非零交叉，故 (1) 对 $B$ 为等式。结合 U04 的 $\mathcal D_q(A)\le\mathcal D_q(B)$ 或 U07 的 $\mathcal D_q(A)\le\mathcal D_q(B)+2m^2\Delta$ 就是 (2)、(3)。$q=4$ 时 U04/U07 的原上界指数 $p=8/3$ 在其适用范围内；$q=3$ 时本稿只用核恒等式，不宣称 (2) 或 (3) 依然可除。
