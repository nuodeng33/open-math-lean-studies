# U61：大行排除及同时转置后的剩余角型

**定理（经典，非 Lean）。** 设 $3<q<4,\ K=q-1,\ p=2q/K$。在 [G04](G04-global-extremal-pencils.md) 的严格上界全局极值中，若有逐格正两列实现 $V=C_p(T)$，先交换列使 $\det V>0$，再按 U59–U60 同比归一使 $H=(VV^T)^{1/K}$ 谱为 $1,t$。记 [U07](U07-two-column-curvature.md) 的归一失配 $m_L=g_{\rm mis}/(VV^T)_{12}$。则
$$
                H_{11}\ge H_{22}\quad\Longrightarrow\quad
                m_L<\sqrt{1-\varepsilon},                            \tag{1}
$$
其中 $\varepsilon$ 见 [U60](U60-large-row-finite-stretch.md)。亦即绝对值很大的失配不能朝大行。§4 给出一般反例归约中同时使用转置的前提，以及必要的同小角型 (8)。尚不排除该角型。

## 1. 谱角与失配

用 $O_\theta=\left(\begin{smallmatrix}\cos\theta&-\sin\theta\\\sin\theta&\cos\theta\end{smallmatrix}\right)$，写
$$
 r=t^K,\quad V=O_\theta\operatorname{diag}(1,\sqrt r)O_\phi^T,\qquad
 0<\theta,\phi<\pi/2 .
$$
最大奇异向量可两侧都取正，余轴由正行列式确定。置
$$
 n=\tan^2\theta,\quad z=\sqrt r\,\frac{\tan\phi}{\tan\theta},
 \quad u=\frac{1-r}{1-t},\quad d=\frac{1-t^q}{1-t}=u+r,\qquad
 H=\begin{pmatrix}h&g\\g&l\end{pmatrix}.
$$
逐格正给 $r<z<1$；大行假设即 $0<n\le1$。于是
$$
 h=\frac{1+nt}{1+n},\quad g=\frac{\sqrt n(1-t)}{1+n},\quad
 v_*=(H^K)_{22}=\frac{n+r}{1+n},\quad
 R=\frac{V_{11}}{V_{21}}=\frac{1+nz}{\sqrt n(1-z)} .
$$
用 $H$ 的谱基计算 $\det V(V^{-1}D(H^q)[P]V^{-T})_{12}$，其中 $P=\operatorname{diag}(1,0)$。中间阵（两侧转角 $\phi$ 前）对角为 $q\cos^2\theta,q\sin^2\theta$，交叉为 $-d\cos\theta\sin\theta/\sqrt r$。故
$$
 m_L=\frac{q\sqrt r\cos(2\theta)\sin(2\phi)/\sin(2\theta)-d\cos(2\phi)}{1-r}
     =\frac{q(1-n)r z-d(r-nz^2)}{(1-r)(r+nz^2)} .                     \tag{2}
$$
归一把 $H$ 除以同一谱尺度、$V$ 除以其 $K/2$ 次方，(2) 不变。

## 2. 匹配点给 $z$ 的上界

取 $H_x=\operatorname{diag}(\sqrt x,1)H\operatorname{diag}(\sqrt x,1)$。设两谱点为 $\lambda_+>\lambda_->0$，定义
$$
 B_x=\frac{\lambda_-\lambda_+^K-\lambda_+\lambda_-^K}{\lambda_+^K-\lambda_-^K}
     =\frac{K-1}{K}
       \frac{\int_{\lambda_-}^{\lambda_+}s^{-K}ds}{\int_{\lambda_-}^{\lambda_+}s^{-K-1}ds}.
$$
两端点随 $x$ 非降，因为同谱阵 $H^{1/2}\operatorname{diag}(x,1)H^{1/2}$ 在半正定序非降。末式为固定正权的区间均值乘正常数，故 $B_x$ 非降（对端点求导或比较截掉与加入的两段）。并且 $B_x\le\lambda_-\le l$。若 $H_x^K=LL^T$ 为下三角正对角 Cholesky 分解，则由两点谱插值
$$
     \sqrt x L_{11}/L_{21}=(xh-B_x)/g .
$$
此量在 $x=1$ 等于 $(VV^T)_{11}/(VV^T)_{12}<R$，在无穷处趋于无穷，故存在 $x=1+c>1$ 与第一列比值匹配。记 $X=c h u$。由 $B_{1+c}\ge B_1$，两时刻比值之差不超过 $c h/g$。$x=1$ 的比值正是 $R$ 的公式取 $z=r$，于是
$$
                z\le\frac{r+X}{1+X}.                                \tag{3}
$$
由 U60 (2)，$1-\rho=t/(hl)$，且 $c<21/20$，故
$$
 X^2<\frac{u^2 r\,h^{2-K}(1+n)}{(n+r)(1-(1+c)\varepsilon)}
     \le\frac{U^2 r(1+n)^2}{(1+nt)(n+r)\,T_0},
 \quad U=1+t+t^2,\quad y=3-K,\quad T_0=1-y/4 .                        \tag{4}
$$
这里 $h^{2-K}\le1/h$，$u\le U$，$\varepsilon\le7y/60$ 给 $(1+c)\varepsilon<y/4$。

## 3. 两个有理多项式盒

置 $d_0=1-y/16<\sqrt{1-\varepsilon}$，$L_0=1-2y/15\le\sqrt{T_0}$，皆可平方核实。反设 $m_L\ge\sqrt{1-\varepsilon}$，则 (2) 给
$$
 q(1-n)r z+n(d-d_0(1-r))z^2>r(d+d_0(1-r)).
$$
因 $n\le1,\ d>1$，左侧随 $z$ 增。代 (3)，乘 $(1+X)^2/[r(1-r)]$ 并移项，得
$$
        C_0+C_1 X-C_2 X^2/r<0,                                      \tag{5}
$$
其中
$$
\begin{split}
 a&=\frac{d-q r}{1-r}=\frac1{1-t}-\frac{K t^K}{1-t^K},
 & b&=q-a,\\
 C_0&=a+d_0+n r(b+d_0),&
 C_1&=2d_0(1+n)+(a-b)(1-n),\\
 C_2&=(b-d_0)r+(a-d_0)n .
\end{split}
$$
有 $1<a\le2,\ b>1$（见下），且 $b-a\le2-y\le2d_0$，故三个 $C_i$ 全正。由凹二次式在零点为正，(5) 仍须在 (4) 的正上端成立。乘 $(1+nt)(n+r)T_0$ 并用
$$
 \sqrt{r(1+nt)(n+r)}\ge r+n\sqrt{rt}\ge r+nt^2
$$
（前式平方差 $nr(1-\sqrt{rt})^2$，后式由 $r\ge t^3$），得
$$
 T_0 C_0(1+nt)(r+n)+L_0 U C_1(1+n)(r+nt^2)-U^2(1+n)^2C_2<0 .        \tag{6}
$$

反之证明左侧非负。固定 $t$，$a(K)$ 递增而凹，因为 $x/(e^x-1)$ 在 $x>0$ 递减凸：二阶导符号为 $(x-2)e^x+x+2$，后者在零点为零且导数 $(x-1)e^x+1>0$。写 $a_j=a(j)$。有
$$
 a_2=1+t/(1+t),\quad a_3=1+(t+2t^2)/U,\quad J=(1+t)U^2,
$$
$$
 a_3-y(a_3-a_2)\le a\le a_3-y\,t^3(5+3t+t^2)/J .                      \tag{7}
$$
右端使用 $a'(3)=t^3(-3\log t-(1-t^3))/(1-t^3)^2$，及 $-\log t\ge2(1-t)/(1+t)$。因 (6) 左侧关于 $a$ 仿射，只需 (7) 两端。再将 $r=t^3+z_0(t^2-t^3)$，覆盖整个 $[t^3,t^2]$，允许与 $y$ 独立。

[check_U61.py](check_U61.py) 乘正因子 $960J$ 清分母，在两端分别取变量 $t,n,y,z_0\in[0,1]$，多重次数 $(12,3,2,2)$。每个单项式 $b_i x^i$ 在该坐标变为 $b_i X^i(1+X)^{D-i}$（$x=X/(1+X)$，$D$ 为该坐标次数），四个变量依次展开。所得两表各 $468$ 项含零，各 $428$ 正，最小均零、最大分别 $55741616,57362096$。故在正象限非负，闭盒由连续性成立。运行方式：启用断言，安装 SymPy，执行 python3 -I check_U61.py。与 (6) 矛盾，得 (1)。

## 4. 在一般反例归约中同时转置

若原问题有严格反例，先补零到相同两行输出上限 $N,N$，在允许任意列数、列宽的此环境取全局最大值 $\gamma>1$。由 G04 取独立外积实现；R10 和 U51 排除三列，$S\succ0$ 排除一列，三角上界排除零格，如 U56 §2（用 R10 代该稿的条件 (1)，且这里用 U51 的一般系数）。[U03](U03-square-full-support.md) 在同一环境把所有块压成 $n_0\times n_0$，$n_0\le N$，保持原 $V$ 与最大比值。**此后**共轭转置依然合法：恰两行两列，输出各 $n_0\le N$，比值不变，因而也是这一环境的全局最大。不对未经压缩或不等上限的表作此断言。

故转置的 $m_R$ 即 (2) 交换 $\theta,\phi$，且两侧都由 R10、U51 (3)、U60 §4 得 $|m_L|,|m_R|\ge\sqrt{1-\varepsilon}$。同时翻转两行和两列把两角均换为余角，$m_L,m_R$ 均反号。由 (1) 及翻转，$\cos 2\theta$ 不为零，且与 $m_L$ 异号；$\cos 2\phi$ 不为零，且与 $m_R$ 异号。(2) 分子第一项与 $\cos2\theta$ 同号，故 $\cos2\phi$ 必与 $\cos2\theta$ 同号。翻转后只余
$$
 \boxed{\quad \theta,\phi>\pi/4,\qquad m_L,m_R\ge\sqrt{1-\varepsilon},
       \qquad d-q\sqrt r>\sqrt{1-\varepsilon}(1-r).\quad}             \tag{8}
$$
末式取两角中较大者，例如 $\theta\ge\phi$，则 $\sin 2\phi/\sin 2\theta\ge1$ 且 $-\cos 2\theta\ge-\cos 2\phi>0$，用 (2) 得
$m_L(1-r)\le(d-q\sqrt r)(-\cos 2\phi)$，正性及 $-\cos 2\phi<1$ 即得。这里的共同小行方向仍待排除。
