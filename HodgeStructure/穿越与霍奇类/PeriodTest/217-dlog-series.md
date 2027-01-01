# 实际形式盘上一次 K 类的全部绝对读数

接 [216](./216-dlog-sources.md) 与主册 [1409](../1409-形式盘上一阶导数的全部高阶系数.md)、[1410](../1410-相容一次K类与实物的差恰是一个幂级数空间.md)。假定 $k=\overline{\mathbb Q}$，$X_0/k$ 光滑连通射影，$X=(X_0)_{\mathbb C}$。本页保留 $\mathbb C/k$ 上的每一层微分。它们在实际盘上有额外限制，逐层任意实现一段有限截断不能消除这些限制。

令 $R=\mathbb C[[t]]$，写 $\Omega^a=\Omega^a_{\mathbb C/k}$。对一元幂级数使用系数逐项的连续微分
$$
        \widehat\Omega^j=\Omega^j[[t]]\oplus dt\wedge\Omega^{j-1}[[t]],
                  \qquad d f=d_{\mathbb C} f+dt\,\partial_t f.
$$
投影取自实际代数微分到上述完备形式的自然映射，无须它为同构。令
$$
     \mathcal I(\omega)=\int_0^t\iota_{\partial_u}\omega(u)\,du,
$$
积分按幂级数逐项算，积分常数取零。定义下列 $k$ 线性子空间
$$
       \mathcal T_a=\left\{\sum_{\nu=1}^N
                 \mathcal I(df_{\nu0}\wedge\cdots\wedge df_{\nu a})
                         : N<\infty,\ f_{\nu j}\in R\right\}
                                    \ \subseteq t\Omega^a[[t]] .       \tag{1}
$$
特别 $\mathcal T_0=tR$。此处每一份 $f_{\nu j}$ 都可以有无限多个任意复系数，只限制所用幂级数的**条数有限**。

设 $V=HH_0(X/k)$，由常族分解
$$
  V=\bigoplus_{0\le a\le p\le \dim X} \Omega^a\otimes_k W_{p,a}.
$$
按 1409 的辨认，取实际盘上的整群到相容整群的箭头
$$
  \Delta:\ker[K_1(X_0\times_k\operatorname{Spec} R)\to K_1(X)]
        \longrightarrow
          \varprojlim_\ell \ker[K_1(X_0\times_k\operatorname{Spec}(R/t^\ell))
                                         \to K_1(X)]
                          \simeq t V[[t]] .
$$
**工作定理。** 使用 216 的实际几何空间 $B_{p,a}\subseteq W_{p,a}$，则
$$
          \boxed{\quad
              \operatorname{im}\Delta=\bigoplus_{p,a}
                                \mathcal T_a\otimes_k B_{p,a} .
          \quad}                                                      \tag{2}
$$
这里是原整群的加法像。没有取有理化、复张成或 $t$ 进闭包。实际盘的定义仍是普通代数 $K_1$。本页证明上界，[218](./218-dlog-inverse.md) 证明反向，[219](./219-dlog-tails.md) 讨论无法逐段检出的余核。

## 一　将实际类还原到有限参数

任给实际类 $\alpha$。按 1410 第一节的有限表示论证，它来自某有限生成 $k$ 子代数 $D\subset R$ 上的 $K_1$ 类，因 $R$ 是这些子代数的滤过并。底是 $k$，并未先把 $\mathbb C$ 当作给定常数域。取 $\operatorname{Spec}D$ 在 $k$ 上的光滑解消，盘的泛点落在原簇泛点，故由适当性提升到解消。缩小为盘中心所在的光滑仿射开部 $S$，得到 $\alpha_S\in K_1(X_0\times S)$ 和 $k$ 态射 $\gamma:\operatorname{Spec}R\to S$。

由 1409 第三节，先从绝对 Hochschild 边缘取 $dt$ 系数，再积分，就给出 $\Delta$。故在上面的 $(p,a)$ 位置，
$$
               \Delta(\alpha)_{p,a}
                         =\mathcal I\big(\gamma^*\eta_{p,a}(\alpha_S)\big).
                                                                    \tag{3}
$$
因为 $S$ 仿射，参数方向无较高上同调，保留 $a$ 枚域微分和一枚 $dt$ 恰好使用 $S$ 上的 $a+1$ 次形式。每个系数都可先在 $R/t^\ell$ 的普通绝对微分中按自然性计算，故 (3) 不需要交换 Hochschild 群与关于环的逆极限。

按 216 式 (1)，$\eta_{p,a}$ 属于 $B_{p,a}$ 张闭形式。只需说明任意闭的正则 $(a+1)$ 形式 $\omega$ 沿 $\gamma$ 的读数都落在 $\mathcal T_a$。

## 二　为什么积分前只用有限份精确楔积

设中心 $\gamma(0)$ 的坐标生成有限生成扩域 $K/k$，$K\subset\mathbb C$。在 $S_K$ 上选中心的 étale 坐标，平移至零，记为 $u_1,\ldots,u_b$。完成环为 $K[[u_1,\ldots,u_b]]$，原形式进入其相对于 $k$ 的完备形式。这里仍有**完整**的 $\Omega_{K/k}$ 方向，平移时的系数微分不能删掉。原弧沿换底后进入此形式邻域，每个 $u_i$ 的像在 $tR$ 中。

赋 $u_i,du_i$ 权一、$K$ 及其微分权零，Euler 导子 $E=\sum_i u_i\partial_{u_i}$ 的收缩满足
$$
                     d\iota_E+\iota_E d=\text{权数}.
$$
因为这个恒等式在系数微分上两端都为零，对每个 $u_i,du_i$ 可直接核对，再按 Leibniz 即得。将闭形式的展开写为 $\sum_{w\ge0}\omega_w$，逐权有
$$
               \omega=\omega_0+d\theta,\qquad
                \theta=\sum_{w>0}\frac{\iota_E\omega_w}{w}.
$$
$\omega_0$ 为纯 $K/k$ 形式，拉到弧上不含 $dt$。给 $K/k$ 取一组有限超越基 $c_1,\ldots,c_s$。$\theta$ 是有限多个从 $du_i,dc_j$ 中取 $a$ 枚外乘的和，系数是 $K[[u]]$ 中的幂级数。故 $d\theta$ 为有限和
$$
                  \sum dH\wedge dh_1\wedge\cdots\wedge dh_a
$$
其中每个 $h_i$ 是一个 $u_i$ 或一枚 $c_j$。拉到弧上再按 (3) 取值，正是 (1) 要求的形式。无穷多个权全并入有限多个系数 $H$，不必在目标空间中取任何无穷和。这就证明 (2) 的正向包含。
