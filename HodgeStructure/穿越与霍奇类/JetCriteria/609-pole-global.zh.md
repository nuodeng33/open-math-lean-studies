# 609　把每次重新选基改成一张全局解析循环

回到 [Cornalba–Griffiths 第 27 节](https://publications.ias.edu/sites/default/files/analyticcycles.pdf#page=83)的全局问题。下面允许换基和换丛，但最终只取**一张**在整个仿射簇上闭的有效整解析循环。逐球各自有界不能直接给出这张循环，因 [第 589 页](./589-pole-tensor.zh.md) 的整基会变，旧构造在内球上的质量可能随外球半径一同发散。

## 一　一般形式

令 $U=Y-D$，$Y$ 光滑复射影，$\dim Y=N$，$D$ 光滑很丰沛，$H^2(Y,\mathcal O_Y(D))=0$。如 [第 583 页](./583-pole-line.zh.md)，用含 $D$ 为第一坐标的嵌入。置 $\rho=|s_D|^{-1}=(1+|z|^2)^{1/2}$，$U_R=\{\rho<R\}$。令 $\Lambda$ 为秩 $l$ 的整格，$1\le l<N$，给 $l$ 份整线性映射
$$
             u_i:\Lambda\longrightarrow H^2(Y,\mathbf Z),\quad 1\le i\le l.
$$
采用同一定向下任意整基 $v_b$，记
$$
                w=\det (u_i(v_b))\in H^{2l}(Y,\mathbf Z).
$$
乘法指杯积。假定有固定 $\gamma>0,\ C>0$，在每个充分大 $R$ 均能选取定向整基 $v_b(R)$，使
$$
 \max_{i,b}\big(1+\|u_i(v_b(R))\|+R\|u_i(v_b(R))^{0,2}\|\big)
                            \le R^\gamma(1+\log R)^C.                       \tag{1}
$$
再要求对每个固定 $L>1$，从 $R$ 到 $LR$ 的整变基矩阵各项绝对值至多 $C_L(1+\log R)^{C_L}$。只在需要的半径列上满足这些条件也够，后文将选取一个足够大的固定 $L$。

**手证结论。** 若 $w|_U\ne0$（有理上同调），则在 $U$ 有闭的有效整解析循环 $Z$，余维 $l$，代表 $w|_U$ 的固定正整数倍，且对一切充分大 $R$ 同时满足
$$
 \boxed{\quad
 \frac{\operatorname{Vol}(Z\cap U_R)}{R^{2(N-l)}}
                 \le R^{l\gamma}\exp\big(C'(1+\log\log R)^2\big).
                  \quad}                                                  \tag{2}
$$
也可以预先指定相反号。这里放大的整数仅依赖 $l,N$。增长上界给一张循环的顺序至多 $l\gamma$，没有给出临界幂下的常数上界。

## 二　一项应用与施工安排

对 [第 587 页](./587-pole-determinant.zh.md) 的极化 K3，$l=21$，$N=42$，$u_i$ 是拉至第 $i$ 槽的映射。对 Lebesgue 几乎每一极化周期，可取 $\gamma=2/21$。同样适用于 [第 588 页](./588-pole-affine.zh.md) 的迹一仿射替代，此时 $N$ 按实际维数取。故有同一张全局闭的实际解析循环达到阶至多二。各项细节和更一般的格在 [第 615 页](./615-pole-globalcase.zh.md)。这仍高于主册 1734 的增长。

依次做五步。

1. [第 610 页](./610-pole-inverse.zh.md) 在球内取有限张带逆的全纯线丛表，估计正反两侧的大小。
2. [第 611 页](./611-pole-cancel.zh.md) 定量取消平凡直和项。
3. [第 612 页](./612-pole-change.zh.md) 取截断的对数行列式，逐邻尺度造出实际丛的全纯同构。
4. [第 613 页](./613-pole-extend.zh.md) 将内球截面送往所有外球，并令内球内的生成性始终足够。
5. [第 614 页](./614-pole-limit.zh.md) 同时控制全部内球的期望体积，最后才取解析循环极限。

没有使用 Oka 同构自带有限阶控制这一额外假设。
