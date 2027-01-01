# 球面上的霍奇类（七）降回同维，只从单个非零交数取回真实代数方向

**工作手证，待复核。** 取任意光滑连通复射影簇 $X^{2p}$，$p\ge2$，记 $N=2p$。下文所有代数类都取有理张成 $\mathcal A^p$。有一张光滑单连通射影簇 $S^{2p}$，典范丛很丰沛，余切丛丰沛，并有有理霍奇态射
$$
  \Phi:H^N(X,\mathbb Q)\to H^N(S,\mathbb Q),
  \qquad T:H^N(S,\mathbb Q)\to H^N(X,\mathbb Q),\qquad T\Phi=1 .
$$
其中 $T$ 来自实际代数对应，$\Phi$ 暂不要求如此。它们满足
$$
 \begin{aligned}
    \Phi H^N(X)&\subset\big(D^N(S)+\mathbb Q c_p(TS)\big)^\perp,\\
    \Phi^{-1}(\mathcal A^p(S)^\perp)&=\mathcal A^p(X)^\perp .       \tag{1}
 \end{aligned}
$$
更具体地，对 $S$ 上任意实际余维 $p$ 循环 $Z$，可取得 $X$ 上一份实际有理循环 $z$，使所有 $\alpha\in H^N(X,\mathbb Q)$ 同时满足
$$
                           \int_S\Phi\alpha\,[Z]=\int_X\alpha\,[z].    \tag{2}
$$
反向每个 $X$ 上的 $z$ 都可如此由某个 $Z$ 取到。这里不声称从 $Z$ 得到 $z$ 的构造是代数对应。

## 一　很一般完全交的推前

取 [VI](./sphere-VI.zh.md) 的大环境 $Y$，$d=\dim Y$，$c=d-N$。用 VI 给出的版本，则 $d\ge2N$。取 $h$ 为其很丰沛外积极化，最后一枚 $\mathbf P^1$ 上为 $\mathcal O(1)$。固定充分大整数 $m$，取 $c$ 张 $|mh|$ 中的很一般成员作依次光滑完全交 $j:S\hookrightarrow Y$。

有一条不需任何猜想的同调像等式
$$
     j_*\mathcal A^p(S)=(mh)^c\mathcal A^p(Y)
          \subset H^{2d-N}(Y,\mathbb Q).                               \tag{3}
$$
从右到左由投影公式。另一方向用普遍完全交。记全体参数的积为 $B$，普遍关联 $\mathcal S\subset Y\times B$ 在 $Y$ 上为 $c$ 个射影丛的纤维积，参数各槽的超平面类即相应相对超平面类。只在取相对 Hilbert 概形时限于光滑且预期维数的参数开部 $B^\circ$。

在 $B^\circ$ 中除去所有非支配相对 Hilbert 分量的像，只有可数批真闭集。于是给定 $S$ 上任一余维 $p$ 整子簇 $Z$，其 Hilbert 点所在的一个不可约分量支配 $B^\circ$。在这个分量上，所有成员作为 $Y$ 中的代数循环有相同的上同调类。确实这是一份固定 $Y$ 中的平坦族，限制到连通曲线或把参数解消后看循环类即可。此处只需**推到 $Y$ 后**恒定。

取该分量内泛有限多截面，缩开后有限平展。将其上的普遍循环推到 $\mathcal S$ 对应的开部，除以多截面次数，取闭包。得到 $\mathcal S$ 上余维 $p$ 的有理循环。它在一般参数的纤维上限制后再推到 $Y$，类为 $j_*[Z]$。按上述射影丛公式展开，在固定参数纤维上含任一参数超平面正幂的项消失，只有来自 $Y$ 的某个 $z_0\in\mathrm{CH}^p(Y)_\mathbb Q$ 留下。故
$$
                           j_*[Z]=(mh)^c[z_0] .                        \tag{4}
$$
证得 (3)。无需断言 $Z$ 自己在 $S$ 上与 $z_0$ 的限制同调。

## 二　明确写出两份箭头

取 VI 的 $A:Y\rightsquigarrow X$、$C:X\rightsquigarrow Y$，写 $L:H^N(Y)\xrightarrow{\sim}H^{2d-N}(Y)$ 为乘 $(mh)^c$ 的同构。置
$$
                     \Phi=j^*L^{-1}A^t,\qquad T=C^t j_* .
$$
$A^t$ 与 $C^t$ 分别移高、移低 $2c$ 次，所以 $T$ 是保次代数对应，$\Phi$ 是保次有理霍奇态射。由 $j_*j^*=L$、$AC=1$ 得 $T\Phi=1$。

弱 Lefschetz 使 $D^N(S)=j^*D^N(Y)$。法丛是 $c$ 枚线丛的和，故 $c_p(TS)\equiv j^*c_p(TY)\bmod D^N(S)$。于是对 $\delta\in D^N(Y)+\mathbb Q c_p(TY)$，
$$
                \int_S\Phi\alpha\,j^*\delta
                     =\int_Y A^t\alpha\,\delta=\int_X\alpha\,A\delta=0.
$$
再由 (4) 得
$$
                \int_S\Phi\alpha\,[Z]
                     =\int_Y A^t\alpha\,[z_0]=\int_X\alpha\,A[z_0].
$$
取 $z=A z_0$ 即得 (2)。反向对给定 $z$ 取 $Z=j^* C z$ 即可。由此知 (1) 两式全部成立。式中惟一运用硬 Lefschetz 逆的地方是形成有理霍奇输入，读回循环的两条路都未用它来制造代数循环。

## 三　单球面的检测目标

按 [Brotbek–Darondeau 定理 0.1](https://arxiv.org/pdf/1511.04709#page=1)，$c\ge d/2$，$m$ 可选得使 $\Omega_S^1$ 丰沛，由伴随同时保证 $K_S$ 很丰沛。弱 Lefschetz 给 $S$ 单连通，且 $h|_S$ 为本原整类。取 $h|_S$ 的一张一般光滑截面，令 $U$ 为仿射补集。按 [III](./sphere-III.zh.md)，$U$ 单连通，每枚非零 $\Phi\alpha$ 的同调对偶乘以某个正整数后都是嵌入 $U$ 的一枚球面，且拉回的环境复切丛平凡。

所以一般有理霍奇猜想等价于如下命题。

> 对任一 $p\ge2$，只取这里的 $S^{2p}$ 和 $U$。对每一枚 $\mathbb S^{2p}\hookrightarrow U$ 的光滑嵌入，若它在 $S$ 上给非零有理霍奇类且环境复切丛在其上平凡，必有一枚 $U$ 上的余维 $p$ 代数循环对这枚球面有**非零交数**。

正向只需对球面的对偶应用原猜想并清分母，因该对偶消去所有正次乘积，已本原，Hodge–Riemann 给自交非零。反向用 VI (2) 的非零 $\alpha$，取 $\Phi\alpha$ 的一枚球面。$U$ 上检出的循环取闭包后由本篇 (2) 得 $\int_X\alpha\,[z]\ne0$，矛盾。

这个反向也可按有限次构造理解。若已知 $X$ 中次有理霍奇空间的一组基，当前已实现部分张成真子空间，则选取与已实现部分正交的非零有理霍奇类 $\alpha$。中次有理霍奇空间交型非退化，故总能这样选。按本节作球面并取一次非零检测，式 (2) 回收的 $z$ 不在先前张成中。所需成功检测次数至多为最初缺少的维数。未给出的是能保证每次有一次成功检测的几何原理，亦未声称这里的 Hilbert 多截面可以有效求得。
