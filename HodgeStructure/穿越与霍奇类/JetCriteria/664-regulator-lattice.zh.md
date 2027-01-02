# 固定扫过集上的全部调节子恰测一个有限秩格的线性等价核

取 [655](./655-regulator-proper.zh.md) 的实闭 $(p,p)$ 形式 $\alpha$，消掉所有 $p$ 维代数子簇。固定一份纯 $p$ 维射影闭集 $Y\subset X$，可以有多个分量。设 $\rho:P\to Y$ 是各分量光滑射影解消的不交并，在一闭集 $\Sigma$ 外不变，$\dim\Sigma\le p-1$，$E=\rho^{-1}\Sigma$ 约化为简单正规交叉除子。记 $j:P\to X$。可在 $\Sigma$ 添加更多小维数位置。

设
$$
 \begin{aligned}
   K_Y&=\left\{D=\sum_{E_i}a_i E_i,\ a_i\in\mathbf Q:
       \ \rho_*D=0 \text{ 于 } Z_{p-1}(\Sigma)_{\mathbf Q},
                 \ [D]=0\text{ 于 } H_{2p-2}(P,\mathbf Q)\right\},\\
   K_Y^{\rm lin}
       &=\ker\big(K_Y\longrightarrow \operatorname{Pic}^0(P)\otimes_{\mathbf Z}\mathbf Q\big).
 \end{aligned}                                                       \tag{1}
$$
各 $E_i$ 为不可约分量。在后一箭头，先清分母和一份整上同调挠元，使相应线丛落在 $\operatorname{Pic}^0$，再按有理系数取值。因此 $K_Y^{\rm lin}$ 恰为 $K_Y$ 中某个正整数倍在 $P$ 的各分量上均主除的元素。$K_Y$ 的维数至多为 $E$ 的不可约分量数。

取光滑实 $(p-1,p-1)$ 形式 $u$ 使 $dd^c u=j^*\alpha$。这里只用每个 $p$ 维分量的顶次积分零及 $\partial\bar\partial$ 引理。定义
$$
                            \lambda_Y(D)=\int_D u .                     \tag{2}
$$
它在 $K_Y$ 上与 $u$ 的选择无关，因为同调零的除子流是 $dd^c$ 恰当的。若 $\alpha$ 改动一份 $dd^c$ 恰当形式，取 $u$ 同时改动相应拉回，由 $\rho_*D=0$ 仍不变。

**第一条等式。** 全部可由支撑在 $Y$ 上的有理函数闭链给出的实读数，恰为 $\lambda_Y(K_Y^{\rm lin})$。

确实每个 $p$ 维支撑只能是一张 $Y$ 分量。将同一分量的函数合并并拉到 $P$，除子和 $D$ 在 $\Sigma$ 外消失，故支撑在 $E$。推前在 $\Sigma$ 上逐项消失，且它本身是各分量的主除子之和。由 Poincaré–Lelong 得 $R_\alpha=\int_D u$。反向对任一 $K_Y^{\rm lin}$ 的元素，取各分量上实现同一正整数倍的函数，再按双有理性送回 $Y$。推前等式保证闭链，除回整数即实现所给读数。

特别地，若 $Y$ 在全部余维一位置光滑，任何此类读数均为零。因为在每一分量上原来的函数都没有余维一的零极。一般时确可先删掉 $\Sigma$ 的所有更低维部分再检验函数的推前闭链，但不能省掉解消上被压缩的除子。
