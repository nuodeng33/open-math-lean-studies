# 468　顶形式的交型只需一阶超额就能补成正半定

这里从 [445](./445-graph-gap-linear.zh.md) 的另一面处理光滑图。下页会允许任意实倍数、任意带重叠的代表，甚至不用整流。设 $V$ 为 Hermitian 空间，$J,\Omega$ 为其复结构和实 Kähler 形式。对实 $2N$ 向量 $\xi$，记
$$
   e(\xi)=\|\xi\|_{\rm mass}-(\Omega^N/N!)(\xi),\qquad
   R_\xi(\alpha,\beta)=\mathrm i^{N^2}(\alpha\wedge\bar\beta)(\xi)
$$
其中 $\alpha,\beta$ 为 $(N,0)$ 形式。质量范数为余质量范数的对偶，在简单向量上即通常体积范数。$R_\xi$ 为 Hermite 型。存在只依赖维数的 $C$ 使
$$
                        R_\xi(\alpha,\alpha)\ge -C e(\xi)|\alpha|^2 .         \tag{1}
$$

## 一　先在实平面上分型

按正倍齐次性，只需先看单位有向简单向量。若 $e\ge1/2$，由有限维范数界即可。否则在所给 $2N$ 维实平面 $P$ 上，$\Omega$ 的正交标准块给出一份与取向相合的正交基 $v_j,w_j$，使
$$
    \Omega(v_j,w_j)=\lambda_j>0,\qquad
           \prod_j\lambda_j=1-e,\quad 0<\lambda_j\le1 .
$$
因为校准值为正可如此定向。各 $\lambda_j\ge1-e$，所以 $|Jv_j-w_j|^2=2(1-\lambda_j)\le2e$。令 $J_0$ 为 $P$ 上由这份基定义的标准复结构。相对于 $J_0,J$，包含 $P\to V$ 的反复线性部分范数至多为 $C\sqrt e$。故把 $\alpha$ 限到 $P$ 后，除 $(N,0)$ 外的分量合计范数至多为 $C\sqrt e\,|\alpha|$，因为外幂中每个该项至少使用一次反复线性部分。

在 $P$ 上的顶次外积中，第一份 $(N,0)$ 与共轭侧非 $(0,N)$ 的部分相乘为零，反方向亦然。两份主项的贡献非负，余下项的绝对值至多 $C e|\alpha|^2$，得 (1)。一般 $\xi$ 用质量单位球是有向单位简单向量的凸包即可，这是有限维对偶，凸包闭因原集合紧。

## 二　同调上为零的一条行

取紧 Hermitian 流形上一张有限质量实 $2N$ 流 $T$，写 $T=\xi\,d\mu$，其中 $d\mu$ 为质量测度，$\xi$ 质量范数一。这种表示可逐个坐标片对系数用测度的极分解。令
$$
      \delta={\bf M}(T)-T(\Omega^N/N!),\quad
      R_T(\alpha,\beta)=T(\mathrm i^{N^2}\alpha\wedge\bar\beta).
$$
设 $\alpha,\beta$ 处处范数至多 $L$，且 $R_T(\alpha,\alpha)=0,\ R_T(\beta,\beta)=1$。则任意光滑标量 $h$ 有
$$
             |T(h\,\mathrm i^{N^2}\alpha\wedge\bar\beta)|
                \le \|h\|_\infty
                          \sqrt{C L^2\delta(1+C L^2\delta)} .                \tag{2}
$$
确实按 (1)，在这两份形式的系数空间中，把 $R_\xi$ 的矩阵加上 $CL^2e(\xi)$ 倍单位阵就正半定。这里对任意线性组合应用 (1)，把常数中的二吸收。非对角项不变，先在矩阵上用 Cauchy–Schwarz，再对质量测度积分用一次，得 (2)。本页不要求流闭，后续选用的总积分条件来自同调。
