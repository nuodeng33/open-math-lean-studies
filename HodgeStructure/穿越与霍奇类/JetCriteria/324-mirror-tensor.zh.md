# 324　奇数次 Dwork 镜像，退化处的一枚不消失周期与完整 Yukawa 除子

**工作手证。** 把 [318](./318-dwork-transvections.zh.md) 中的次数改成任意奇数 $d\ge5$，令 $n=d-2,\ N=n+1$。对
$$
 X_t=\{\tfrac1d\sum x_i^d-t\prod x_i=0\}\subset\mathbb P^{d-1},\qquad
 B_d=\mathbb A^1\setminus\mu_d
$$
用全部积为一的 $d$ 次根对角变换模标量构成 $G$。记
$$
 M_t=H^n(X_t,\mathbb Q)^G,\quad
 \omega=\operatorname{Res}(\Omega/Q_t),\quad
 P=\frac1{|G|}\sum_{g\in G}[\Gamma_g]
            -\frac1d\sum_{j=0}^n h^j\boxtimes h^{n-j}.
$$
这里 $h$ 为超平面类。$P$ 在上同调上恰投到 $M_t$。它是实际代数对应。$M$ 为秩 $N$ 的有理辛局部系统，每个型 $(n-i,i)$ 恰一次，$\omega$ 是 $F^n$ 的无零截面。只需在费马点取 [318](./318-dwork-transvections.zh.md) 的常值字 $1,\ldots,d-1$ 即得型和秩。光滑处的顶式无零性由伴随公式给出。

下面的计算也给出一条独立于超几何分类的单值群证明。关于标准 Dwork 族的已知单值计算，可对照 [Katz](https://web.math.princeton.edu/~nmk/dworkfam64.pdf)。

## 一　无穷点与连通性

[319](./319-dwork-labels.zh.md) 的降极与消因子对常值字 $\mathbf1$ 逐字适用，那里仅用整数 $d$ 下的恒等式和费马字符非零条件。故所有周期满足
$$
 \Big(\prod_{a=0}^{N-1}(\theta-a)-t^d(\theta+1)^N\Big)I=0,
                   \qquad\theta=t\partial_t.                         \tag{1}
$$
在 $0$ 处 $\omega$ 到 $\nabla_{\partial_t}^n\omega$ 分别给出上述各常值字的非零基元，因而这些周期已经取到全解空间。

在 $u=1/t$ 处以 $u\partial_u$ 写伴随系统，最高系数是单位，指标多项式差常数即 $(s-1)^N$。按 319 第二节的缩圈论证，局部特征值全部为一。固定解只能是亚纯的。确实对形如 $u\partial_u V=A(u)V$、$A$ 全纯的系统，单值解沿任意径向用有界矩阵范数积分，增长至多为 $C|u|^{-c}$，所以给出亚纯芽。非零固定解的 Laurent 首项阶数必为 $1$，两份独立的固定解不可能有此性质，因可消首项。故无穷点单值为单个 $J_N(1)$。

在 $t^d=1$ 处，每点给非平凡秩一幺幂。确实 [318](./318-dwork-transvections.zh.md) 第一、二节及第三节的循环共轭对合数仍成立。坐标边界无低次奇上同调，排除固定向量；每个坏值的节点是单个自由轨道，故偏差秩至多一；它们彼此共轭且不能全零。

把这些偏差的像线按辛配对非零连边。已知像线张满，否则其公共正交给固定向量。各连通分量的张成空间互相正交，故为非退化直和，各单值都逐分量保持。无穷处的单个 Jordan 块排除非平凡直和。于是按 [320](./320-dwork-symplectic.zh.md) 第一节括号传播，代数单值群是整个 $\operatorname{Sp}(M)$。

## 二　有限退化处有阶零的固定周期

把 (1) 除以最高阶系数后，次高阶系数为
$$
                a(t)=-\frac{N(N+1)t^{d-1}}{2(1-t^d)}.
$$
这里第一项 $\prod(\theta-j)=t^N\partial_t^N$，第二项展开用 $(\theta+1)^N$ 中 $\partial_t^{N-1}$ 的系数 $N(N+1)t^{N-1}/2$。在 $\alpha\in\mu_d$，$a$ 留数是 $N/2$，全部更低阶系数至多一阶极点。取局部变量 $v=t-\alpha$，方程乘 $v^N$ 后可用 $v\partial_v$ 的全纯伴随系统，指标多项式为
$$
            s(s-1)\cdots(s-N+2)\left(s-N+1+\frac N2\right).
$$
固定解亚纯，因而非零固定解的阶数属于 $\{0,1,\ldots,N-2\}$。固定解空间维数为 $N-1$，逐次消首项使各基向量阶数两两不同，遂每种阶数都取到。特别所有单值不变周期都全纯，至少一枚在 $\alpha$ 不消失。普通有限点同样有此结论。沿有限分歧换底时也成立，因为幺幂矩阵任何正次幂的固定空间均相同。

## 三　顶次配对

记 $\omega^{(i)}=\nabla_{\partial_t}^i\omega$、$Y(t)=\langle\omega,\omega^{(n)}\rangle$，用中次交型。由 Griffiths 横截性有
$$
 \langle\omega^{(i)},\omega^{(j)}\rangle=0\quad(i+j<n),\qquad
 \langle\omega^{(i)},\omega^{(n-i)}\rangle=(-1)^iY(t).
$$
第二式来自对第一式求导。因此 $0\le i,j\le n$ 的配对行列式为 $Y^N$。同一式用一组平坦基展开为非零常数乘周期 Wronski 行列式 $W$ 的平方。在零点此量非零，故由 Abel 公式
$$
              N\,Y'/Y=2W'/W=-2a,\qquad
              Y(t)=\frac{C}{1-t^d},\qquad C\ne0 .                    \tag{2}
$$
写成 $Y(t)(dt)^n$ 后换参数只需按 $n$ 次微分拉回；若把顶式乘以函数 $g$，整个量乘以 $g^2$。两个断言都由所有总求导次数小于 $n$ 的项配对为零立得。
