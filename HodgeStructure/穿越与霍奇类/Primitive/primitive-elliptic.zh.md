# 单个秩二椭圆投影可同时检验原簇的全部有理霍奇类

独立复核及两个加强。这里给出精确归约和可直接推回的中次版本。尚未得到一般投影的代数代表。下文一律取有理 Betti 上同调和代数循环。

## 1 复核单个类与次数

设 $X$ 光滑连通复射影，$\dim X=m$，很丰沛极化 $H$。取非零有理 $(p,p)$ 类 $x\in P^{2p}(X)$，$1\le p\le\lfloor m/2\rfloor$。固定任意椭圆曲线 $E$，其极化取很丰沛束。择 $s\ge p$，$i=2s+1$，$T=(\mathbb P^1)^{2s}$，$M=X\times E\times T$。用分量很丰沛类之和为 $L$，各 $\mathbb P^1$ 的系数一致，取一。用 $m$ 个独立方程，次数 $(1,\ldots,1,d)$，取很一般光滑完全交 $j:Y\hookrightarrow M$，故 $\dim Y=i$。令
$$
  \theta_k=\prod_{\nu=1}^k(h_{2\nu-1}-h_{2\nu}),\qquad
  U(e)=x\otimes e\otimes\theta_{s-p},\quad
  B(e)=1\otimes e\otimes\theta_s,\quad e\in H^1(E).
$$
其中 $h_\nu$ 为 $\mathbb P^1$ 的点类。两份都是带相同 Tate 扭的霍奇嵌入。它们在 $M$ 上本原，因为 $(h+h')(h-h')=0$，故 $L_T^{2s-2k+1}\theta_k=0$。在 $X,E,T$ 三因子，非零的杯乘次数上限之和分别为 $(m-2p)+0+2p=m$ 和 $m+0+0=m$，恰到 $\dim M-i$。限制后仍本原，因 $[Y]=dL^m$ 且弱 Lefschetz 给 $H^{i-2}(Y)$ 全来自 $M$。中次限制单射，故嵌入保留。

在 $Y$ 的交型下两份正交。交叉项在 $X$ 上要求 $\int_X xH^{m-p}$，而 $m-p\ge m-2p+1$。两个自身交型分别为 $H^1(E)$ 的辛型乘非零有理数 $\kappa_U,\kappa_B$，由 Hodge–Riemann 二者同号。对 $J=j^*(U+B)$ 在整个 $H^i(Y)$ 取正交投影 $P_J$，在其它次数置零。它对应 $Y^2$ 上纯中次的秩二有理霍奇类。若 $x$ 已代数，$J$ 由 $E\times Y$ 上余维 $s+1$ 的循环实现，具体用
$$
 \pi_E^1=[\Delta_E]-[0\times E]-[E\times0].
$$
其转置按中次交型复合并除以 $\kappa_U+\kappa_B$ 即给 $P_J$，相应符号按对应作用约定。反向若 $P_J$ 代数，则
$$
               P_J\circ j^*B
                  =\frac{\kappa_B}{\kappa_U+\kappa_B}J
$$
为实际代数对应，故 $j^*U$ 也代数。这里甚至只须某个代数对应在 $j^*B$ 上作用为 $J$ 的非零有理倍。单纯知道 $P_J$ 为霍奇态射没有这项输入。

**如何从 $Y\times E$ 返回。** 假定 $(j\times1)^*\eta$ 代数，其中
$\eta\in H^i(M)\otimes H^1(E)$ 是固定有理类。它在全部方程变化时单值不变。清分母用相对 Hilbert 概形之积表示带号循环，扔掉可数个不支配参数底的分量的像。支配分量取泛有限多截面，取迹除次数，因给定类平坦且不变，得到实现它的相对循环。完整关联族乘 $E$ 在 $M\times E$ 上是各方程求值核的射影丛积。循环闭包后用射影丛公式，限制回一般纤维，参数超平面项均消失。得到 $M\times E$ 上有理循环 $Z$，满足 $(j\times1)^*[Z]=(j\times1)^*\eta$。在第二个 $E$ 作用 $\pi_E^1$，其余次数全部消失。弱 Lefschetz 给 $H^i(M)\hookrightarrow H^i(Y)$，故 $\eta$ 本身代数。这个步骤只用一份 $Y$，不需要 $B(M)$ 或 $B(Y)$。

应用于 $U$ 的对应后，所得类为 $x\otimes\pi_E^1\otimes\theta_{s-p}$，把两个 $E$ 排在一起时固定统一符号。与 $\pi_E^1$ 再交，积分为 $-2$。在 $T$ 上与 $\theta_{s-p}$ 的代数对偶相交积分，即得 $x$。故 $P_J$ 代数当且仅当 $x$ 代数。主稿选择的最小奇数 $i\ge m$ 完全可用，若只检验一个余维则可直接取 $s=p,\ i=2p+1$，不要求 $i\ge m$。$p=0$ 已知且应单列，以免 $U=-B$。

## 2 一枚秩二投影同时包含全体原始方向

下面在维数上只多用两级。取 $k=\lfloor m/2\rfloor,\ s=k+1,\ i=2k+3$。令 $x_1,\ldots,x_N$ 为 $X$ 所有正余维有理原始霍奇空间的分次基，$x_j$ 的余维为 $p_j\in[1,k]$。先按 $\sum_{p=1}^k b_{2p}(X)$ 确定容量 $N_0\ge N$，不要求在选取 $Y$ 以前已知全部霍奇类。

取一张有理曲面 $S$，为 $\mathbb P^2$ 在 $2(N_0+1)$ 个不同点的吹起。例外曲线记为 $E_0,\ldots,E_{2N_0+1}$，$S$ 的极化取
$$
          H_S=tH_{\mathbb P^2}-\sum E_\ell,\qquad t\gg0 .
$$
这里 $H_{\mathbb P^2}$ 表示拉回类。例外理想的相对很丰沛性及高次扭转给很丰沛束。令
$$
          \delta_j=E_{2j}-E_{2j+1},\quad 0\le j\le N_0.
$$
这些类都本原，且 $\int_S\delta_j\delta_\ell=-2\,\mathbf1_{j=\ell}$。换取
$$
 T=(\mathbb P^1)^{2k}\times S,\qquad
 B(e)=1\otimes e\otimes\theta_k\otimes\delta_0,\qquad
 U(e)=\sum_{j=1}^N x_j\otimes e\otimes\theta_{k-p_j}\otimes\delta_j .
$$
仍用 $M=X\times E\times T$ 和 $m$ 个独立方程。现在 $\dim T=i-1$ 未变。每一项在 $X,E,(\mathbb P^1)^{2k},S$ 四个因子的非零杯乘次数上限之和为 $m$。计算交型时，两枚 $\delta$ 已占满曲面顶次，故其正交性直接保证所有不同项之间交型为零。由极化，每个非零项对交型的贡献同号。

只取 $J=j^*(B+U)$ 这一枚嵌入。第一节的正交投影、复合与一次摊开给完整的 $U$ 代数对应。与 $\delta_j$ 相交后沿 $S$ 积分只余第 $j$ 项。再沿 $\mathbb P^1$ 各因子和两个 $E$ 取对偶，得到每一枚 $x_j$ 的实际代数代表。反向则由各 $x_j$ 构造投影。因此
$$
      \boxed{\ \mathrm{HC}(X)\quad\Longleftrightarrow\quad
                    P_J\text{ 在 }Y^2\text{ 上代数}.\ }                   \tag{2}
$$
最后用到有理 Lefschetz 分解，任一霍奇类分成原始霍奇类乘非负次极化。此处只需极化正幂的代数性。若 $N=0$，$B$ 单独给出已知投影，结论仍对。

这一枚投影**依赖所选原始霍奇基**。等式没有给出从方程自动辨识基的算法，也不能用存在某枚代数椭圆投影来替代指定的投影。$d$ 取高时，固定前 $m-1$ 份光滑方程后用 [Howe §4](https://arxiv.org/pdf/1610.05720#page=20)，$P^i(Y)$ 的消失部分有任意大的连通辛单值。等价性本身不使用这条大群结论。

## 3 中次情形在任意光滑成员直接推回

先把一般原题归约到 $m=2p$ 的原始有理类。这里可直接用第一节的一次摊开去掉辅助 $E$，即对 $2p<m$ 取很一般 $2p$ 维光滑完全交，$x$ 的限制仍本原，若代数则由射影丛公式与弱 Lefschetz 恢复 $x$。这样不要求 $B(X)$。这一中次归约为传统论证，参看 [Kerr 讲义第 7 节](https://math.wustl.edu/~matkerr/539a/IC7.pdf#page=1)。

对 $m=2p$，第一节直接取 $s=p$，$i=2p+1$。此时 $Y\to X\times E$ 两端同维，推前基本类由 $[Y]=dL^{2p}$ 给出次数 $d(2p)!$。因此对任一预期维数的光滑完全交，$U$ 的限制代数即可推回 $X\times E$ 并除以次数，再用两个 $E$ 的对角恢复 $x$。不需要很一般，也不要求 $Y$ 的消失单值。

还可将 $2p$ 个辅助曲线改为单个 $\mathbb P^p$。在 $M=X\times E\times\mathbb P^p$ 中只切 $p$ 次，次数 $(1,\ldots,1,d)$，$Y$ 的维数仍为 $2p+1$。用 $t$ 记 $\mathbb P^p$ 的超平面。参考椭圆嵌入改为 $B(e)=\beta\cdot e$，其中
$$
              \beta=\sum_{j=0}^p(-1)^j
                   \frac{\binom pj}{\binom{2p}j}\ H^j t^{p-j}.
$$
它是 $X\times\mathbb P^p$ 上的非零代数原始类。事实上 $H,t$ 生成的两条 Lefschetz 串上，降算子分别给 $H^j\mapsto j(2p-j+1)H^{j-1}$ 与 $t^h\mapsto h(p-h+1)t^{h-1}$，相邻项精确消去。$x$ 与 $\beta$ 正交仍因 $\int_X xH^p=0$。投影 $Y\to X\times E$ 的次数现在为 $d$，同一推回成立。这个多项式正是[调和核](./primitive-harmonic.zh.md)中 $(b,n)=(p,2p)$ 的系数。它使参考嵌入本原，并不在 $\beta$ 中加入任何未知类。

## 4 已知机制与仍缺的几何

一般的一级霍奇子结构、代数中间 Jacobian 与几何余维支撑之间有经典关系。可参看 [Achter–Casalaina-Martin–Vial 的相关结果及参考文献](https://arxiv.org/abs/1611.07471)和 [Izadi–van Straten 及相关特例](https://ems.press/content/serial-article-files/26537#page=16)。固定椭圆因子上的一次类、Lefschetz 分解、Hilbert 摊开、投影与取迹本身都属标准工具。本次定向文献核对没有找到将上述多重次数、一个已知正交参考位置及单个指定秩二投影合在一起的完全相同陈述。没有据此主张首创。

这些操作不解决图方向本身如何由子簇给出。尤其很大的消失单值只作用在 $V$ 上，图的两份都在固定的环境块内。若用它们已经是霍奇子结构这一事实直接推出有代数投影，等同于把本页所求结论当前提。
