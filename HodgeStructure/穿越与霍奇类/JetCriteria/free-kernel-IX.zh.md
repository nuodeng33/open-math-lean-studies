# 去掉零系数九　只靠原簇的一点就能消掉最后一项

沿[第八份](./free-kernel-VIII.zh.md)，$m\ge N+1$，$I$ 是删去第 $j$ 行的标号集。记 $\alpha\in A^u(S)$，$u$ 可任取。若 $m-1=N$，则 $\mathcal L_I$ 此处只指将 $S$ 端送入 $U_I$ 的实际图操作，未合并剩余有限点。置 $M_I=Q_{V_I}T_{U_I}\mathcal L_I$。记
$$
 b:V_I\times W_j\hookrightarrow V_m,\qquad
 i:H_I\times W_j\hookrightarrow H_m,\qquad
 k:U_m\hookrightarrow U_I\times W_j .
$$
闭嵌入 $\sigma:S\hookrightarrow\mathbf P^N$ 用 $L^2$。本页所有箭头仍可附乘光滑 $R$。

## 一　未加号的全部边界公式

在 $e_m A^{u+m-d}(V_m)$ 中，有
$$
 b_*\big(M_I(\alpha)\boxtimes\eta_j\big)
             =2M_m(h\alpha)+(-1/2)^{m-1} E_m\,\operatorname{pr}_{R*}\alpha .
                                                                          \tag{1}
$$
这里 $\eta_j=H_{w_j}-H_{u_j}$，$\operatorname{pr}_R:S\times R\to R$。只有第二项含 $S$ 的顶维积分。

为证，先在 $H_m$ 取
$$
         \Gamma=i_*(T_{U_I}\mathcal L_I\alpha\boxtimes\eta_j).
$$
第一份第三节的同一横截方块给出
$$
   Q_U\Gamma=(-1)^{m-2}k^*(\mathcal L_I\alpha\boxtimes\eta_j)
                 =(-1)^{m-1}2\mathcal L_m(h\alpha) .
$$
第二等号正是第二份的带支撑积分，计算仅用 $\alpha$ 位于 $S$ 上。故沿 $U_m$ 分解时，$\Gamma$ 的特殊项是 $2T_U\mathcal L_m(h\alpha)$。

为还原全部普通项，写 $f:H_m\to Y_m\times\mathbf P^N$，并记
$$
        \Gamma-2T_U\mathcal L_m(h\alpha)=\sum_{\ell=0}^{m-2}c^\ell f^*Z_\ell .
$$
沿 $f$ 推 $c^b$ 倍，$0\le b\le m-2$。特殊项积分恒为零，因为在 $\mathbf P^{m-1}$ 上次数不足。$\Gamma$ 是从 $\mathbf P^{m-2}$ 的自由位置推来，故对 $b<m-2$ 也为零。另一方面
$$
       f_* c^v=
           \begin{cases}
             1 & v=m-2,\\
             x & v=m-1,\\
             0 &\text{其余},
           \end{cases}
$$
因为在环境中 $H_m$ 的类为 $x+c$。从 $b=0$ 依次算到 $m-3$，得出 $Z_{m-2},\ldots,Z_1$ 全为零。

在 $b=m-2$ 时留下
$$
           Z_0=(\mathrm{incl}_{U_I})_*\mathcal L_I\alpha\boxtimes\eta_j
                 =(-1/2)^{m-1}E_m\,\sigma_*\alpha .                   \tag{2}
$$
最后一式可回到 $\mathcal L_I$ 的源。先在 $T\times Y_I$ 上要求 $u_s=\kappa_s$ 对每个 $s\in I$ 成立，各自的图类是
$H_{u_s}+H_{\kappa_s}$，各方程在不同的射影位置，故取普通交即可。施 $e_I$ 后仅有 $H_{u_s}=-\eta_s/2$ 的乘积保留，因为所有 $H_{\kappa_s}$ 在交换下不动。将图上 $p_T^*\alpha$ 推回得到 $\sigma_*\alpha$，这正给 (2)。

最后对 $\Gamma$ 应用 $Q_V$。与 $V_m\times\mathbf P^N$ 的换底得到 $V_I\times W_j\times\mathbf P^N$，因 $c_j=0$ 在 $V_m$ 是正则除子而横截。故结果为 (1) 左侧。对 (2) 则仅沿 $\mathbf P^N$ 积分，给 $\operatorname{pr}_{R*}\alpha$，从而 (1) 成立。全部计算对任意次上同调也成立，所有换序因子均为偶次。

## 二　用一枚点消去所有普通项

取 $R$ 为点，$\alpha=[s_0]$ 为 $S$ 上任一点，$h\alpha=0$。则 (1) 给出
$$
                E_m=(-2)^{m-1} b_*\big(M_I([s_0])\boxtimes\eta_j\big).
$$
因此 $E_m$ 和它乘任意类都在 $V_m^\circ$ 限成零，第八份 (3) 的普通项一项不剩。再用 (1) 即知 $M_m(h\alpha)$ 自身都能从这个指定边界推前。

这个消去允许 $m=N+1$。此时 $E_m$ 在 $V_m$ 中也已为零。在 $H_m$ 取 $E_m c^N$。其 $Q_U$ 为零，故沿 $U_m$ 只有 $c^b$、$b<N$ 的普通项。用上面的 $f_* c^v$ 递推得
$$
                 E_m c^N=\sum_{\ell=0}^{N-1}
                         (-1)^{N-1-\ell}E_m x^{N-\ell} c^\ell .
$$
施 $Q_V$，左边为零，右边只有 $\ell=0$ 给 $\pm E_m|_{V_m}$，如所断言。后续只需在全非零开部消去。
