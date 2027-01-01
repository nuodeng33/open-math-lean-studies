# 在所有位置使用同一个有理式。五次参数由四十五个线性正规方程共同回收

在 [442](./442-norm-reader.md)、[443](./443-secant-square.md) 的模型中，取全部排列为共同的标记集。这一页把 $d_i$ 做成对称的一张实际表，以便中央的平方根直接为所需的交替式。横向离开中央以后，允许的有理修正依赖其余各槽。尤其不把 [449](./449-one-fifth-root.md) 已经排除的单标号纵坐标拿来作候选。

## 一　只在辅助曲面上插值一次

取 $\omega$ 如 442 的非零一次式。以 $\partial$ 记对偶的底导数，在固定平凡化下保持 $x$ 不变。在含全部标点的 $T$ 的半局部环内，取 $E_0=E_0(x,\theta)$ 在每枚标记 $p_i,\beta_i$ 的值满足
$$
                E_0(p_i,\beta_i)^2=\partial F(p_i,\beta_i).
$$
各处值均非零，各自符号可先固定。存在 $A,B$ 同时满足
$$
                        \partial F=E_0^2 + A F_x+B F .
                                                                    \tag{1}
$$
因为 $F,F_x$ 在所取点集恰为约化完全交。选取 $E_0$ 后仅须解这个线性式。

现仅从**原来的** $(x_i,\theta_i)$ 计算一枚首一五次式 $\widehat P$，不使用 $r_i$ 或 $h$。先将首一五次式写成 $P_0+\sum_{a=1}^{45} b_a L_a$，其中 $P_0$ 固定，$L_a$ 是整个低次空间的基。记
$$
         U_{ia}=L_a(x_i,\theta_i),\quad v_i=P_0(x_i,\theta_i).
$$
取同一份函数 $\rho(x,\theta)$ 在某四十五枚给出满秩评价的点上值为一，其余点上值为零。按
$$
            W=\operatorname{diag}(\rho(x_i,\theta_i)),\qquad
              \widehat b=-(U^t W U)^{-1}U^t W v
$$
定义 $\widehat P$ 的系数。中心分母是所选子式的平方，故在所有排序上有定义。这不是复共轭转置。凡有一份经过所取全部点的首一五次式，$\widehat P$ 必精确等于它，尤其在 $Z$ 上如此。

对所有槽令
$$
       d_i=\left.
             \frac{A-\partial\widehat P/\widehat P_x}{E_0^2}
                                        \right|_{(x_i,\theta_i)} .
                                                                    \tag{2}
$$
这里先冻结 $\widehat b$ 再取 $\partial$。所有分母都是单位。由 442 得到一份 $P$ 在**新**位置 $(r_i,\theta_i)$ 的公共零点表。它与 $\widehat P$ 无须相同。这次 $r_i$ 的公式中真的使用全部位置，不把冻结参数的微分误作独立选根。

## 二　各枚中央求值逐项恢复

记 $\gamma_i$ 为 442 的 $B_i$，避免与 (1) 的 $B$ 混淆。于 $Z$ 上有
$$
                  \gamma_i=\frac{\partial N_P(\theta_i)}
                                    {E_0(x_i,\theta_i)^2} .            \tag{3}
$$
事实上 $r_i=x_i$。固定 $P$，按 $P_x\ne0$ 的根作底导数，在 $N_P=u_iF(r_i,\theta_i)$ 中得到
$$
         \partial N_P=u_i(\partial F-F_x\partial P/P_x)
                 =u_i E_0^2(1+F_x d_i).
$$
这里 $u_i$ 的导数所乘的 $F$ 已为零。最后一个等式用 $P=\widehat P$ 及 (1)、(2)。因此 442 的 $\lambda_i\gamma_i$ 在中央各自就是 $E_0^{-2}$，此处 $G$ 规范为 $N_P$。

在 443 的九十维片上，固定 $G=N_P-h^2$。整张片的 $\prod_i\partial G(\theta_i)$ 有确定的交替平方根。将 $\mathcal L^{15}$ 的一组基在这些点的求值表记作 $L$，另取四十五个相同标架下的有理函数的求值列 $V$，使 $C=[L,V]$ 在标记点可逆。由插值即可。置
$$
           Q=\operatorname{diag}(1/\partial G(\theta_i)),\qquad
                       M=L^t Q V .
$$
因 $L^t Q L=0$，有 $\det(C)^2\det Q=(-1)^{45}\det(M)^2$。于是 $\mathrm i^{45}\det(C)/\det(M)$ 是所需的根。它在重排下变相应符号。

因此取
$$
                \Psi_i=
       \frac{\gamma_i E_0(x_i,\theta_i)^2}{\partial G(\theta_i)}
$$
可将 [443 式 (2)](./443-secant-square.md) 的目标改成 $\prod_i\Psi_i$ 的平方性。每枚 $\Psi_i$ 已经在中央严格为一。在 $h$ 的理想下，甚至 $\Psi_i-1$ 落在其平方内，因为 $F_i=h_i^2/\gamma_i$，所有没有在 $\partial G$ 中出现的数据均取自 $D_{\bf d}$，而 $\partial G-\partial N_P=-2h\partial h$。尚未在九十维片上取得整个乘积的根。
