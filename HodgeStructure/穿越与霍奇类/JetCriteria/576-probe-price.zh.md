# 576　任意变动秩 $h$ 都以 $\sqrt h/s$ 的均值信号控制完整曲率

固定 $r$，令 $s$ 充分大。$G=\operatorname{Gr}_{\rm quot}(r,F)$，$F=\mathbf C^s$。给任意 $1\le h\le s$、$0<\rho\le1/2$，所用内积只许
$$
                 \|A-I\|_{\rm op}\le\rho,\qquad
                           \operatorname{rank}(A-I)\le h .              \tag{1}
$$
对任意光滑映射 $\phi:X\to G$，在源的任意 Hermitian 度量下测量。

**工作定理。** 有至多 $C_r s$ 枚预定内积满足 (1)，使逐点
$$
          \frac1m\sum_{\ell=1}^m |(\phi^*\omega_{A_\ell})^{0,2}|
                 \ge c_{r,n}\frac{\rho\sqrt h}{s}\,
                                       |(\phi^*F_Q)^{0,2}| .             \tag{2}
$$
$F_Q$ 仍为标准商联络曲率，$n$ 为源复维。常数不依赖 $s,h,\rho$。因此在任意 $1\le a\le\infty$，将每项绝对值换为 $L^a$ 范数仍成立。这里明确按先取每份读数的范数再平均计费。

## 一　沿对偶内积动一条直线

用 $G$ 到 $F^\vee$ 中 $r$ 维子空间的自然同构。固定一点，取标准分解
$$
              F^\vee=P\oplus W,\qquad P=Q^\vee,\quad \dim P=r .
$$
切矢为 $U:P\to W$。在**对偶**系数空间上取内积 $I+tH$，$H$ Hermitian，$\|H\|\le1$，$\operatorname{rank} H\le h$。用 $A(t)$ 记原空间上对应的内积。$|t|\le\rho/2$ 时 (1) 确实成立，由取逆矩阵的谱公式即可。

在图坐标上去掉统一的非零常数，Plücker 型的读数为
$$
    M_t(U,\bar V)=\operatorname{tr}\left[
      B_t^{-1} V^\dagger
       \left(1+tH_{WW}-t^2 H_{WP}B_t^{-1}H_{PW}\right)U
                                      \right],\qquad B_t=1+tH_{PP}.
$$
这是子丛度量 $B_t$ 的逆乘商度量的公式，后者即 Schur 补。故
$$
         M'_0(U,\bar V)
                 =\operatorname{tr}\left[
                        H\,\operatorname{diag}(-V^\dagger U,UV^\dagger)
                                      \right].                           \tag{3}
$$
另一方面标准子丛在该点的 Chern 曲率为 $-V^\dagger U$，由图坐标的度量 $1+Z^\dagger Z$ 直接微分可得。标准商 $Q$ 取负转置即可。

## 二　由有限值给出零点处导数

令 $Z=U_1\otimes\bar V_1-U_2\otimes\bar V_2$，把上述测试线性用于 $Z$。$M_t(Z)$ 的分母可取 $\det(B_t)^2$，分子次数至多 $2r$，因 $B_t^{-1}$ 的分子次数至多 $r-1$。这里特意用对偶内积作线性变化，分母次数只依赖 $r$。取 $[-1/2,1/2]$ 内固定的 $2r+1$ 枚不同实数 $u_i$，其中一枚为零。在 $t=\rho u$ 上作一次 Lagrange 插值，得到
$$
                     |M'_0(Z)|\le C_r\rho^{-1}
                                      \sum_i |M_{\rho u_i}(Z)|.
$$
确实分母在这些点统一有界，零点的值为一，对 $u$ 的导数在零点至多 $2r\rho$，对 $u$ 求导后再除 $\rho$ 即得。

## 三　同一批表同时控制所有点

用[第 575 页](./575-probe-matrix.zh.md)，取 $b=3r$，固定其矩阵 $H_j$。第 571 页的两份反全纯切向测试总给出上面形状的 $Z$。置
$$
  T(Z)=\operatorname{diag}(-V_1^\dagger U_1+V_2^\dagger U_2,\,
                                     U_1V_1^\dagger-U_2 V_2^\dagger).
$$
第一块秩至多 $r$，第二块至多 $2r$，故整张矩阵秩至多 $3r$。它是 $F^\vee$ 上的复矩阵，不要求为 Hermitian。随点变动取 $P,W$ 的正交分解时，始终在固定 $F^\vee$ 上评价 $H_j$ 与这枚算子的迹。

因此对每一对切向位置，(3) 的平均绝对值至少是
$c_r\sqrt h\,\|T(Z)\|_F/s$。该范数至少为第一块的范数，也就是曲率测试范数。用第二节有限取值估计，在全部 $(j,i)$ 上平均。最后在源端酉基所有位置求和，维数只依赖 $n$。正好得到 (2)。

第 571 页给显式的较小枚数常数；本页另给统一于 $s,h,\rho$ 的信号界。取 $h=s$、$\rho$ 固定时，读数尺度为 $s^{-1/2}$。仅动一个方向时变成 $s^{-1}$。
