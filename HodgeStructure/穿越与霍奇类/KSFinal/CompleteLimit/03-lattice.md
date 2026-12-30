# 环面的单值轨道在整格上生成全部消失同调

在光滑参数空间上固定一个纤维 $Y$，记
$$
     P=\ker\!\left(H_m(Y,\mathbb Z)\longrightarrow
                         H_m(\mathbb P^N,\mathbb Z)\right).
$$
普通弱 Lefschetz 定理和对偶给 $Y$ 中间以外整同调自由，中间整同调亦自由。后一句可由万有系数定理及 $H_{m-1}(Y,\mathbb Z)$ 自由得出。$P$ 是直和因子。$m$ 奇时 $P$ 是全体，$m$ 偶时商为一份 $\mathbb Z$。本系列用的是$P$ 的对偶格 $P^\vee$，即 $H^m(Y,\mathbb Z)$ 除以环境像，不把整本原格与其整对偶混同。

[上两份](./02-perturb.md)的环面 $\tau$ 位于 $L=1$，故其在射影空间中同调为零。设单值群为 $\Pi$。则
$$
                          \mathbb Z\langle\Pi\tau\rangle=P .
\tag{1}
$$

## 一　只用一次交数

普通双点的消失球 $\sigma$ 与 $\tau$ 交数为 $\pm1$。由整 Picard–Lefschetz 公式，对应局部绕行 $T$ 满足
$$
                        T\tau-\tau=\pm\sigma .
$$
故 $\sigma$ 及其轨道均在左侧。判别集的单普通双点开集不可约，因而路径连通。沿它平移小横截圆盘，给出全部普通消失球属于同一轨道的结论，方向只差符号。沿光滑参数空间内的路径运到原基点不会改变这一叙述。关于 Picard–Lefschetz 方法和消失圈可参考 [Schnell 的综述段落](https://www.math.stonybrook.edu/~cschnell/pdf/papers/tube.pdf#page=9)；这里须确认整生成而非只要有理生成。

## 二　核查整生成

固定一份由前 $r-1$ 个方程截出的光滑完全交 $W$，维数 $m+1$。在最后一份方程上取一般 Lefschetz 铅笔。它的普通消失球属于上面的全参数族，因换标量提升射影参数路径不影响同调。弱 Lefschetz 给 $H_m(W,\mathbb Z)\simeq H_m(\mathbb P^N,\mathbb Z)$，只需计算 $Y\to W$ 的核。

记铅笔光滑基底为 $C$，维数 $m-1$，吹起得 $\widetilde W\to\mathbb P^1$，删去一份光滑纤维 $Y_\infty$ 得 $W^\circ$。整系数下有
$$
      H_m(Y)\longrightarrow H_m(W^\circ)\longrightarrow
                          H_m(\widetilde W)\longrightarrow H_m(W).
$$

* 第一箭头的核由铅笔消失球整生成。事实上在仿射直线上取一份包含全部临界值的闭盘，以互不相交内部的弧连接光滑基点与临界值。盘外径向收缩，盘内沿弧取 Lefschetz 柄分解，每个普通双点在实维 $m+1$ 附加一个消失 thimble。于是相对整同调 $H_{m+1}(W^\circ,Y)$ 的生成元的边界就是这些球。这里使用的是 Lefschetz 铅笔的拓扑柄定理。
* 第二箭头单射。配对长正合列中只需 $H_{m+1}(\widetilde W)\to H_{m-1}(Y_\infty)$ 的交截满射。例外除子是 $C\times\mathbb P^1$，取 $C$ 上循环乘整条 $\mathbb P^1$ 就给出 $H_{m-1}(C)\to H_{m-1}(Y_\infty)$，后者由整弱 Lefschetz 满射。$m=1$ 时同样用 $H_0$。
* $H_m(Y)\to H_m(W)$ 的核在 $H_m(\widetilde W)$ 中也为零。由吹起公式，普通推前之外只须检验与例外除子相交后推到 $C$ 的 $H_{m-2}(C)$ 分量。它等于原循环与 $Y$ 内的 $C$ 相交。弱 Lefschetz 给 $H_{m-2}(C)\simeq H_{m-2}(\mathbb P^N)$，低于零取零，故推到射影空间即能检验。因 $C$ 在 $Y$ 上的类来自射影空间，投影公式给零。

这证明所需的整生成。特别可选一份固定的有限生成清单 $\sigma_1,\ldots,\sigma_\mu$。其中每项是至多两枚 $\tau$ 轨道元素的带符号和。因第一条的描述，$\mu$ 可用该铅笔的临界值数目。
