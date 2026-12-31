# 非约化完全交的独立复核 III　任意低于总次数的正则列与有限阶周期

下面的论证先独立完成，尚未看 W1144 以后。它给出主线二阶情形的另一种证明，还允许所有 $a_i<d$，代价是在次数接近 $d$ 时使用更高的实际周期。全为手证，未做 Lean 形式化。

## 一　结论

记 $X\subset\mathbb P^{2m-1}$ 为次数 $d\ge3$ 的光滑超曲面，$m\ge2$，$S=\mathbb C[z_1,\ldots,z_{2m}]$，$\mathfrak m=(z_1,\ldots,z_{2m})$，$F$ 是方程。取原始有理 $(m-1,m-1)$ 类 $\lambda$。取 $m$ 枚齐次正则列 $Q_i$，$1\le a_i=\deg Q_i<d$，$J=(Q_i)$，$a_*=\max a_i$，$\delta=\sum(a_i-1)$。置
$$
                 s=m(d-2),\qquad
                 R=\left\lfloor\frac{\delta}{d-a_*}\right\rfloor+1.
$$
记 $M_r$ 为只在 $S_{s+rd}$ 上取值的周期泛函
$$
       M_r(P)=\frac{(m+r-1)!}{(m-1)!}
             \int_\lambda \operatorname{Res}\frac{P\Omega}{F^{m+r}},
             \qquad 0\le r\le R .
$$
其中 $M_0=L,M_1=M$。假定
$$
                 M_r(J^{r+1})=0\qquad (0\le r\le R).
 \tag{1}
$$
则 $\lambda$ 在 $V_{\mathbb P}(J)$ 的**包含于 $X$ 的约化不可约分量**的原始类的有理张成内。

特别当 $d>\delta+a_*$ 时 $R=1$，只需主线的两项。允许非约化、非常规交叉和偏离 $X$ 的其他分量。$r=0$ 的输入已经要求 $J\subset\operatorname{Ann}L$。未证明任意类能提供 (1)。

## 二　局部上同调中需要的有限层

用 I 中的 $C=H^m_J(S)$，$C_r=0:_C J^{r+1}$，$C_{-1}=0$，$D=H^{2m}_{\mathfrak m}(S)$，$D_r=0:_D J^{r+1}$。取常方向 $v_1,\ldots,v_m$ 使 $g_j=\partial_{v_j}F$ 与 $Q_i$ 组成参数系。用 $g$ 的带支撑 Čech 复形 $\mathcal C_g^\bullet$，次数从零至 $m$，差分写 $\check\delta$。有
$$
 \begin{aligned}
 C_r&=\left\{\sum_{|\nu|\le r}
                 \left[\frac{P_\nu}{\prod_i Q_i^{1+\nu_i}}\right]
                       \ \middle|\ P_\nu\in S\right\},\\
 H^k(\mathcal C_g^\bullet C_r)&=0\quad(k<m),\qquad
 H^m(\mathcal C_g^\bullet C_r)=D_r\ \subseteq D .
 \end{aligned}
 \tag{2}
$$
证明时把 $S$ 看成 $B=\mathbb C[Q_1,\dots,Q_m,g_1,\dots,g_m]$ 上的有限齐次自由模。确实，取 $S/(Q,g)$ 的齐次基的提升，按次数归纳张成，再由完全交 Hilbert 级数比较即是自由基。在 $B$ 中 $C$ 的基本项是 $Q$ 的各次严格负幂乘 $g$ 的普通多项式。被 $J^{r+1}$ 消去恰好要求上式的 $|\nu|\le r$，每个这样的单项式在 $g$ 上自由。再取 $g$ 上同调即在每一枚 $g_j$ 处也只留严格负幂。回到 $S$ 只需张上所选的有限自由基。所得同构是自然的两重 Čech 计算，故与局部化、微分及各层包含相容，未假设多项式坐标变换为 étale。

外微分 $\partial$ 使 $C_{r-1}$ 进入 $C_r\otimes\Omega^1$，$D_{r-1}$ 同理。可直接看分母，也可微分 $J^{r+1}$ 消去关系。$\theta=dF\wedge$ 保持层。两者与 $\check\delta$ 逐项交换，在形式方向反对易。权增量依次为零和 $d$。

## 三　同时降下全部泛函

用 $D$ 的齐次对偶把 $M_r$ 写成 $\mu_r\in D_r$，权 $-(m+r)d$。取 $z$ 的负幂模型，$\mu_r$ 在 $z^{-\eta-\mathbf1}$ 处的系数为 $M_r(z^\eta)$。微分 $\partial_a$ 在这里对偶于测试多项式上的 $-\partial_a$。故 Griffiths 降极点公式恰为
$$
                 \theta\mu_r+\partial\mu_{r-1}=0,\qquad
                 \mu_{-1}=0 .
 \tag{3}
$$
$r=0$ 时用原始霍奇类给出 $\nabla F$ 被 $L$ 消去。$r>0$ 时，$M_r(F_aP)=M_{r-1}(\partial_aP)$，阶乘已吸收常数。

在 $0\le r\le R$ 同时构造
$$
       \xi_r^k\in\mathcal C_g^k(C_r\otimes\Omega_S^{m-k}),
       \qquad \mathrm{wt}(\xi_r^k)=-(k+r)d,\qquad 0\le k\le m .
$$
先取 $\xi_r^m$ 表示 $\mu_r$。所有负 $r$ 下标按零计。再按 $k=m,m-1,\ldots,1$ 向下要求
$$
               \check\delta\,\xi_r^{k-1}
                           =\theta\xi_r^k+\partial\xi_{r-1}^k.
 \tag{4}
$$
顶步右边在 $D_r$ 中为零，因为 (3) 和 (2) 的单射。以后每步右边是 Čech 余闭的，这是把 (4) 代入，再用 $\theta^2=\partial^2=\theta\partial+\partial\theta=0$。因此 (2) 使其有原像。逐权取原像即可。这里 $\check\delta$ 不带形式次数的总化符号，(4) 本身已经固定了所需递推符号。

底步令 $\alpha_r=\xi_r^0$，由 $H^0(\mathcal C_g^\bullet C_r)=0$ 得
$$
               \theta\alpha_r+\partial\alpha_{r-1}=0.
 \tag{5}
$$
$C_r\otimes\Omega_S^m$ 的最低权至少是 $-\delta-r a_*$。由于 $R(d-a_*)>\delta$，权 $-Rd$ 处根本没有元素，所以 $\alpha_R=0$。由 (5) 得到一个**有限和**
$$
              \alpha=\alpha_0+\cdots+\alpha_{R-1},\qquad
                           (\partial+\theta)\alpha=0 .
 \tag{6}
$$
当 $R=1$ 时，这也独立地证明同时闭性。不需要预先证明 $\ell$ 随标架交替，也不必展开带平方分母的 $M$。

## 四　首项没有丢失原泛函

在不带 $r$ 的 $C$ 上同样有 $H_g^k(C)=0$ 对 $k<m$ 且 $H_g^m(C)=D$。考虑 $\mathcal C_g^\bullet(C\otimes\Omega_S^\bullet)$ 和 $\theta$。先做 Čech，最低总次数 $m$ 只余 $\ker(\theta:D\to D\otimes\Omega^1)$。先做 $\theta$，所有 $k>0$ 列里有一枚 $g_j$ 可逆，用 $\iota_{v_j}/g_j$ 收缩，故总次数 $m$ 只余 $H^m(C\otimes\Omega_S^\bullet,\theta)$。两个同构之间的对应正由 (4) 的 $r=0$ 部分给出，差一个由总化选择决定的共同号。即
$$
                  [\alpha_0]_\theta\quad\longleftrightarrow\quad\mu_0.
 \tag{7}
$$
或者只把形式限制到 $v_1,\ldots,v_m$ 的方向。此时 $\theta$ 变成 $g$ 的 Koszul 楔积。$m$ 次上同调为 $C/(g)C$，其到 $D$ 的边缘映射是
$$
             [c]\longmapsto \pm[c/(g_1\cdots g_m)] .
$$
将 $c\,dx_1\wedge\cdots\wedge dx_m$ 在各 $g_j$ 开集上逐次用 $\iota_{v_j}/g_j$ 解开即得此公式，每个有序子集的分母只出现一次，符号固定。尤其若 $\alpha_0$ 在该标架上的读数为 $[\ell/\prod Q_i]$，原泛函就是
$$
             L(P)=\pm\operatorname{Res}_{Q,g}(\ell P).
$$
这里固定起始 $z$ 体积元，可容许同一个非零规范常数。

若 (6) 在扭曲复形中正合，I 的最高权论证仍适用，因为其余 $\alpha_r$ 都是负权。故 $[\alpha_0]_\theta=0$，由 (7) 得 $L=0$。从 $\alpha$ 中减去任何权零、同时闭的分量基本流后，结论也适用于首项之差。分量基本流的存在、纯性和与分量周期的比较见 IV。
