# 球面上的霍奇类（三）在单连通仿射开部中嵌入球面，环境复切丛已经平凡

**工作手证，待复核。** 继续 [I](./sphere-I.zh.md) 与 [II](./sphere-II.zh.md)，$p\ge2$。在所有这些结论里还可同时做到

* 在**同一张** $S$ 上固定一份很丰沛光滑超平面截面 $H$，开部 $U=S\setminus H$ 光滑仿射且单连通。
* 令
$$
              D'=D^{2p}(S)+\mathbb Q\,c_p(TS).
$$
  同一枚实际对应满足
$$
                         T_*:(D')^\perp\twoheadrightarrow H^{2p}(X).
$$
* $(D')^\perp$ 内每个有理类乘一正整数后，都是一枚**光滑嵌入**
  $\varphi:\mathbb S^{2p}\hookrightarrow U$ 的 Poincaré 对偶（在紧 $S$ 中取同调类）。拉回的环境复切丛 $\varphi^*TU$ 作为复向量丛平凡。若原类为非零霍奇类，则球面的自交符号仍严格是 $(-1)^p$，故没有假设法丛本身平凡。

## 一　一枚额外陈类约束

把 I 中单连通的 $V_0$ 换成 $V_0\times V_0$。$J_0$ 后接到两个因子的拉回之差。I 第二节的插值式给出到 $H^{2p}(V_0\times V_0)$ 的箭头 $D$。在末端再取两因子交换的反对称部分。它仍在 $J_0$ 的像上单射，因为交叉 Künneth 位置不同，取差后不丢原输入。

在有序互异点开部，$Y$ 的切丛拉回为 $V^r$ 切丛的限制。沿 $g_s$ 拉回，每枚活动位置给 $T(V_0\times V_0)$ 加平凡丛，固定位置全给平凡丛。故全部切丛陈类读数都不随这两因子互换而改变，特别 $c_p(TY)$ 也被上述反对称读数消去。

为了选定下一步的极化，将 $Y$ 再换成 $Y\times\mathbf P^1$，$R$ 的构造前置箭头照旧后接投影拉回，取 $D$ 前先限到任一固定点。该乘积的 $c_p$ 同样被消去。令 $S$ 为其中光滑依次丰沛完全交，维数 $2p$，次数仍选得 $K_S$ 很丰沛。按伴随法丛正合列，$c_p(TS)$ 与 $c_p(T(Y\times\mathbf P^1))$ 的限制之差在 $D^{2p}(S)$。因为法丛为若干线丛的和，所有带它的正次项都是至少两份正次的乘积，这里用了 $p\ge2$。于是 I 的证明在把 $D^{2p}(S)$ 扩成 $D'$ 后仍成立。

## 二　只用一个仿射开部

在后添的 $Y\times\mathbf P^1$ 上取一枚很丰沛外积线丛，射影直线位置取 $\mathcal O(1)$，限制到 $S$ 后记为 $L$。按整弱 Lefschetz，在二次上同调限制为同构，故 $c_1(L)$ 是本原整元。$S$ 单连通，Hurewicz 给 $\pi_2(S)\simeq H_2(S,\mathbb Z)$。因而 $c_1(L)$ 在 $\pi_2(S)$ 上取值满到整数。

考虑 $S$ 在 $L$ 嵌入下的去顶仿射锥 $P$，即 $L^{-1}$ 的非零向量丛。由圆丛同伦正合列，$P$ 单连通，且
$$
                     \pi_i(P)\simeq\pi_i(S)\qquad(i\ge3).
$$
在仿射锥的环境空间取一般的仿射超平面 $\ell=1$，得到 $P\cap(\ell=1)$，按投影它正是 $U=S\setminus H$，其中 $H$ 由 $\ell=0$ 给出且光滑。由 [Hamm–Lê 拟射影 Lefschetz 定理 1.1.1 与 1.1.3](https://numdam.org/item/10.24033/bsmf.2023.pdf#page=5)，$P$ 有由这个截面添加实维至少 $2p+1$ 的胞腔得到的相对同伦型。这里用 $P$ 为光滑拟射影、$\dim_\mathbb C P=2p+1$，一般仿射超平面等价于射影闭包环境中常数项非零的一般射影超平面。

于是 $U$ 单连通，且
$$
                  \pi_{2p}(U)\twoheadrightarrow\pi_{2p}(P)
                                      \xrightarrow{\sim}\pi_{2p}(S).
$$
由 II 得所需球面映射，而且可以在 $U$ 中取。再用 [Levine 引述的 Whitney 嵌入推论 1.8](https://math.mit.edu/juvitop/old/notes/2014_Fall/JPLEVINElectures.pdf#page=6)。因 $U$ 实维为 $4p$、单连通且 $2p>2$，每个 $\pi_{2p}(U)$ 中的类都能用嵌入表示。该推论只须源球面紧，不要求靶为紧流形。

## 三　切丛与法丛的差异

一枚这样的嵌入对应 $\beta\in(D')^\perp$ 的正整数倍，故
$$
            \int_{\mathbb S^{2p}}\varphi^*c_p(TU)
                              =N\int_S c_p(TS)\,\beta=0 .
$$
所有低阶正次陈类在球面上亦为零。由复 Bott 周期性及有理拓扑陈特征同构，$\widetilde K^0(\mathbb S^{2p})\simeq\mathbb Z$，该丛约化类为零。因复秩为 $2p$ 已在稳定范围，即实际平凡。也可用 clutching 描述和 $U(j+1)/U(j)=\mathbb S^{2j+1}$ 验证 $\pi_{2p-1}U(2p)$ 到稳定群的同构。

因此实定向法丛 $\nu$ 稳定平凡，因为球面本身的切丛稳定平凡。若要写出实际法丛，长正合列
$$
            SO(2p)\longrightarrow SO(2p+1)
                            \longrightarrow\mathbb S^{2p}
$$
表明其 clutching 类来自 $\pi_{2p}\mathbb S^{2p}=\mathbb Z$。边界把一送到球面的切丛，Euler 数为二。故 $\nu$ 的 Euler 数为 $2k$，且它是 $T\mathbb S^{2p}$ 沿某个次数 $k$ 的球面自映射的拉回。

每个 $\beta\in(D')^\perp$ 都本原，因为它消去极化乘以任意低两次类。若它非零且为霍奇型，Hodge–Riemann 交型给
$$
                2k=\int_S(N\beta)^2\ne0,\qquad
                            \operatorname{sign}(k)=(-1)^p .
$$
所以这里即使能把环境复切丛平凡化，也没有把球面本身变成复子簇。事实上在这个仿射开部根本没有正维射影子簇。下一步应当关注可在紧化上产生非零配对的代数循环，而不要求把球面的支撑原样保留。
