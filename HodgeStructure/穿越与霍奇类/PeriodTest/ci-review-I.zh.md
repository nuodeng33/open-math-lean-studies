# 非约化完全交的独立复核 I　不离开带支撑局部上同调的单射

本稿按主线给出的构想独立推导，尚未看 W1144 以后的证明。记 $S=\mathbb C[z_1,\ldots,z_{2m}]$，$J=(Q_1,\ldots,Q_m)$ 是齐次正则列，$\Delta_Q=\prod Q_i$，$\delta=\sum_i(\deg Q_i-1)$。设 $F$ 齐次正次数 $d$，梯度无射影公共零点，$g_i=\partial_{x_i}F$ 是一组常方向，使 $(Q,g)$ 为 Artin 完全交。写
$$
                    T=H^m_J(S),\qquad K^j=T\otimes_S\Omega_S^j .
$$
各 $K^j$ 保留分次，$z_a,dz_a$ 都取权一。微分 $\partial$ 表示通常的外微分，$\theta=dF\wedge$。两者在局部上同调上的权增量分别是零和 $d$，且反对易。每个元素只有有限多个权分量，因为计算用代数局部化，未作完备化。

假定 $\alpha\in K^m$ 齐次权零，$\partial\alpha=\theta\alpha=0$。在给定坐标下 $\alpha$ 的 $dx_1\wedge\cdots\wedge dx_m$ 系数为 $[\ell/\Delta_Q]$，$\ell\in S_\delta$。**若 $\alpha$ 在 $K^\bullet$ 的 $\partial+\theta$ 上同调中为零，则 $\ell\in(Q,g)$。** 尤其，若 $\delta<d-1$，这一系数本身就在 $T$ 内为零。若对一般坐标的系数都有简单分母，则整个 $\alpha=0$。

## 一　只需比目标低一次的 Koszul 消失

$\theta$ 在 $K^\bullet$ 上的上同调只可能在 $j=m$。理由是取带支撑 Čech 复形
$$
 S\longrightarrow\bigoplus_i S_{Q_i}\longrightarrow\cdots
   \longrightarrow S_{\Delta_Q}
$$
与 $(\Omega_S^\bullet,dF\wedge)$ 的双复形。先取 Čech 同调，正则列给出唯一一行 $K^\bullet$，位移 $m$。先取梯度楔积同调，因 $\nabla F$ 长度 $2m$ 且为正则列，未局部化处只余次数 $2m$ 的有限长 Jacobian 商，其余各处在该商上可逆一个原点消失的齐次式，全部为零。所取双复形有界，故得到消失。

若 $\alpha=(\partial+\theta)\beta$，$\beta\in K^{m-1}$，先只留权为 $d$ 整倍数的那些分量。若最高权 $u>-d$，则 $\theta\beta_u=0$。上一步给 $\beta_u=\theta\gamma_{u-d}$，把 $\beta$ 减去 $(\partial+\theta)\gamma_{u-d}$，最高权严格降低。这一过程只做有限次。若 $m=1$，核本身为零，无需负次项。于是
$$
                             \alpha=\theta\beta_{-d}.
$$
右边读取纯 $x$ 坐标系数只能得到 $g_1 T+\cdots+g_mT$。

## 二　为什么单个简单分式仍读得出 $\ell$

因 $m$ 是 Čech 复形最后次数，取商直接得
$$
  T/(g)T \simeq H^m_J(S/(g)).
$$
在 $S/(g)$ 中 $Q_1,\ldots,Q_m$ 仍为正则列。简单分式 $\ell/\Delta_Q$ 在右边为零当且仅当 $\ell\in(Q,g)$。例如用
$$
 (Q_1^{r+1},\ldots,Q_m^{r+1}):(\Delta_Q)^r=(Q_1,\ldots,Q_m)
                 \quad\text{在 }S/(g)
$$
逐次约去各 $Q_i$ 即可。故上述读取不需要先转到无支撑顶形式，也不需要核对那一转换中的符号。若只欲得到原周期泛函为零，$\ell\in(Q,g)$ 已足够。

这只断言同时 $\partial$ 闭和 $\theta$ 闭的齐次、简单分母部分的单射。一般带支撑扭曲上同调中并不要求每个代表都有这种形式。
