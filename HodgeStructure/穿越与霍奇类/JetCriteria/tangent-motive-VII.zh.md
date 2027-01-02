# 二次切面整分拆七　保留的中位是自交负二，整系数下不能拆成普通层与支撑层

沿[第六份](./tangent-motive-VI.zh.md)，每个分量的奇二次面 $Q_W$ 的整基为 $c_i$。令
$$
                  \omega=\sum_{a=0}^{r-1}\ell^{r-1-a}h^a,
             \qquad \chi(z)=j_*(\omega p^*z).
$$

## 一　没有两族差时的整公式

直接计算
$$
                   j^*\chi(z)=(\ell^{r}-h^r)p^*z.                   \tag{1}
$$
由 $h^r=2c_r$，对 $i\in B_0$ 乘 $c_{2r-2-i}$ 再向 $Z$ 推，恰全零。因此 $\chi$ 落在 $P_\Delta^+$ 内。它与 $j_*(c_{r-1}p^*z)$ 只差所删 $U_i$ 的像，故就是把该单项投到补位置。

按第六份第三节，$T_W(c_{r-1})$ 向 $Q_y$ 推为一，较低 $c_a$ 推为零。由同一例外图及第三份式 (3)，得
$$
     [\,z\times Q_y\,]_{D}=(0,\ldots,0,\chi(z)),
                   \qquad \chi^t\chi=-2\operatorname{id}.              \tag{2}
$$
第二式用 (1) 乘 $\omega$ 再积分，只有 $-h^{2r-1}$ 达到顶次，它在 $Q_W$ 上度为负二。$z$ 为 $k-2r$ 维时，$\chi(z)$ 在 $\widetilde\Delta$ 为 $k-r$ 维，配合 $P_\Delta^+(r)$ 正确。

这里 $\chi^t$ 用的是 $\widetilde\Delta$ 上的转置。直接在 $D$ 上用 $\iota_*(z\times[Q_y])$ 的箭头和其转置，系数反而是正二，因为 $Z\times Q_y$ 在 $D$ 内的法丛为 $L|_Z\otimes\ker(W\to\mathcal O_{Q_y}(1))$，其顶陈类在 $Q_y$ 上积分为二。故 (2) 也没有要求第六份的动机同构是两份交型的等距。

特别 $[z\times Q_y]_D=0$ 时 $2z=0$ 且 $\ell^r z=0$，后一式来自 (1) 乘 $o$。取 $\mathbf Z[1/2]$ 系数后，$-\chi\chi^t/2$ 是 $P_\Delta^+$ 中一份同构到 $h(Z)(r)$ 的投影。

## 二　与整交复形比较

令 $\pi:\widetilde\Delta\to\Delta,\ i:Z\hookrightarrow\Delta$。横向是复维 $2r$ 的普通节点。以 $L_Q$ 记奇二次面 $Q_W$ 上 $\mathcal O(-1)$ 的圆丛。由 $h c_{r-1}=2c_r$ 和其它各档的单位乘法，Gysin 序列给
$$
   H^0(L_Q,\mathbf Z)=\mathbf Z,\quad
   H^a(L_Q,\mathbf Z)=0\ (0<a<2r),\quad
   H^{2r}(L_Q,\mathbf Z)=\mathbf Z/2 .
$$
故按第四份的次数约定，在截断到 $2r-1$ 时，整交复形就是 $\mathbf Z_\Delta$。

照第四份，在 $R\pi_*\mathbf Z$ 中按 $U_i,\ i\in B_0$ 删去整直和部分，记所得补复形为 $K^+$。沿 $Z$，$\mathcal H^{2r}$ 正是 $Q_W$ 上由 $c_r$ 给出的常层；其余正次上同调层为零。零次层按自然常数映射为 $\mathbf Z_\Delta$，故有三角
$$
    \mathbf Z_\Delta\longrightarrow K^+
       \longrightarrow i_*\mathbf Z_Z[-2r]\longrightarrow
                                      \mathbf Z_\Delta[1].            \tag{3}
$$
其超上同调实现第六份的整动机补项。

在每个横截小盘内，(3) 的接合都是非零二挠。确实原点带支撑的 $H^{2r+1}(\mathbf Z_\Delta)$ 是链接的 $\widetilde H^{2r}(L_Q,\mathbf Z)=\mathbf Z/2$。相应 $H^{2r+1}(K^+)$ 以原点为支撑是零，因为它是 $R\pi_*\mathbf Z$ 同一带支撑群的直和项，而后者由光滑例外 Thom 同构等于 $H^{2r-1}(Q_W,\mathbf Z)=0$。故 (3) 的连接给从 $\mathbf Z$ 到 $\mathbf Z/2$ 的满射。全底上的 $\mathcal H^{a}(i^!\mathbf Z_\Delta)$ 对 $a<2r+1$ 均为零，下一档就是常层 $\mathbf Z/2$，故连接类全局也恰为阶二。

这样，整数分拆中保留中位确有局部理由。这里证明的是 (3) 在导出层范畴不分裂，不能据此断言每个例子的绝对上同调或 Chow 群都不能另行整分裂。
