# 从通用相切关联算出一枚顶陈类。它恰是一个族差的整提升

令 $r\ge1$。取 [491](./491-contact-zero.md) 的 $Q\subset\mathbf P(V)$，$q$ 为所用二次型。以 $x$ 为第一位置、$y$ 为第二位置，
$$
 M=\{([x],[y])\in\mathbf P(V)\times Q:B_q(x,y)=0\},
     \qquad N=M|_{[x]\in Q}.
$$
写 $\ell=h_x,\ h=h_y$。令
$$
  0\to W\to V\otimes\mathcal O_Q
             \xrightarrow{B_q(-,y)}\mathcal O_Q(1)\to0 .
$$
于是 $M=\mathbf P_Q(W)$，按直线约定，$W$ 秩为 $2r+1$，$M$ 上沿 $x$ 的直线为 $\mathcal O_M(-\ell)$。记
$$
  K=c_{2r}\big(W/\mathcal O_M(-\ell)\big)
           =\sum_{j=0}^{2r}(-h)^j\ell^{2r-j}.
$$
令 $T:\mathrm{CH}_s(Q)\to\mathrm{CH}_{s+r}(M)$ 为主册 1764 的相切项，即从第一位置的判别式 $Q$ 沿旗标平面丛推到 $M$。本页的**整恒等式**为
$$
                      K\cap[M]=\pm T(\eta_x)\quad
                                    \text{在 }\mathrm{CH}_{2r}(M).    \tag{1}
$$
$\eta_x$ 是第一位置两族极大平面之差。下文用此恒等式计算任意 $r$ 时 [493](./493-contact-elliptic.md) 的两份截面之差。

## 一　所有普通坐标为零

以 $f:M\to\mathbf P(V)$ 为第一投影。$M$ 的环境除子类是 $\ell+h$，恒等式
$$
                      (\ell+h)K=\ell^{2r+1}+h^{2r+1}
$$
中第二项在 $Q$ 上为零。因此
$$
     f_*(a_j\cdot K)=0\quad(0\le j<2r),\qquad
         f_*(\eta_y\cdot K)=0 ,
$$
第一个式子用主册 1764 的 $a_j$。按 1765 的 $R$，$\mathbf P(V)$ 中 $R(K)$ 的推前为
$f_*(\xi\cdot K)$，由上式全零，故 $R(K)\in\mathrm{CH}_r(Q)$ 是 $s\eta_x$，$s\in\mathbf Z$。确实 $Q\to\mathbf P(V)$ 在此档只取两族系数和。

$T(\eta_x)$ 的所有普通坐标也为零。由 491 式 (2) 的同一次通用计算，这些坐标是零或先以 $\ell$ 的低次幂乘 $\eta_x$ 后推至 $\mathbf P(V)$ 的倍数，故全部消失。又因 $RT=1$，按主册 1766 的坐标单射得到
$$
                            K\cap[M]=s T(\eta_x).
$$

## 二　另一个投影给一，因而系数必为整单位

沿 $M\to Q$ 的第二投影，$K$ 在每个纤维 $\mathbf P^{2r}$ 上的积分为一，因为最高 $\ell$ 项为 $\ell^{2r}$。因此将上式推至 $Q$ 得
$$
                     [Q]=s\,(\operatorname{pr}_y)_*T(\eta_x).
$$
右端为整系数，而 $\mathrm{CH}_{2r}(Q)=\mathbf Z[Q]$。这就证明了 (1)，亦给 [492](./492-contact-kernel.md) 第一节的 $\theta$ 模超平面幂为单位的另一证明。

## 三　切一份新二次型

取光滑 $Q'=(q'(x)=0)$，要求 $B=Q'\cap Q$ 光滑且为真截面。令
$$
                        I=M\times_{\mathbf P(V)} Q' .
$$
$I$ 光滑，因不在相切处时纤维光滑，在相切点 $[x]=[y]$ 则用 $B$ 的横截性。沿 $Q'$ 换底将 (1) 限为
$$
        K|_I\cap[I]=\pm T_I(\eta_x|_B)
                                  \quad\text{在 }\mathrm{CH}_{2r-1}(I).
                                                                     \tag{2}
$$
这里 $T_I$ 是 $I\to Q'$ 对应的同一旗标操作。可直接对第一位置上的 $Q'$ 作精细 Cartier 拉回，左端为通常限制。右端先将沿 $Q$ 的输入限到 $B$，再作平坦拉回和适当推前，因为它们与这一精细交相容。$B$ 在 $Q$ 上为真 Cartier，故得到 (2)。
