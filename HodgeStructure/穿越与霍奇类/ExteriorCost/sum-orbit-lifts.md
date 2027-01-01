# 在射影群上把大块读成简单群，把剩余内部作用变成有限颜色

沿 [160](./sum-orbit-socle.md) 的有限不可约本原复线性群 $G\le\operatorname{GL}_d(\mathbf C)$，标量群 $Z$，记 $\Gamma=G/Z$，且
$$
           E=\bigoplus_i E_i,\quad T=\prod_j T_j,\qquad
           \sqrt{|E|}\prod_j d_j\le d,\quad d_j\ge2 .
$$
其中 $ET$ 是 $\Gamma$ 的全体极小正规子群生成的群。本页及后两页对任意 $H\le\Gamma$ 估计两个共轭的交。置 $L=\log(2d)$。为避免混淆，下文称实际作用在有限域向量块上的变换为“线性变换”，作用在其标量中心扩张上的为“提升变换”。并未要求扩张分裂。

## 一　完整的忠实资料

$E_i$ 为特征 $p_i$ 的空间。按 [157](./sum-orbit-linear.md) 第二节用本原直和分块，所有块统一标作 $W_x$。$W_x$ 的素特征记 $p_x$，维数 $c_x$，置
$$
                   l_x=c_x\log p_x,\qquad
                         \sum_x l_x=\log|E|\le 2\log d .
$$
各位置在 $\Gamma$ 作用下相互搬运，在每个搬运类内从一处用真实群元选定统一标架。于是内部的线性变换都在相应的本原块稳定子像 $B_x$ 内。$B_x$ 取 [171](./sum-orbit-factor.md) 的三种。

记 $\widetilde W_x$ 为 $W_x$ 在 $G$ 中的整份原像，含 $Z$。用相同标架搬运这些群。$\Gamma$ 的以下资料合起来忠实：

* 各 $T_j$ 间的搬运与群同构。
* 各 $W_x$ 间的搬运及其上各 $\widetilde W_x$ 间的提升变换，后者是由共轭得到、在 $Z$ 上恒等的群同构。

确实若均平凡，由 160 第三节该元在 $E$ 中，又与整个 $\widetilde E$ 交换，故由交替双字符非退化为单位。不要求各 $\widetilde W_x$ 间交换。每份给定的线性变换上，可能的提升变换至多 $p_x^{c_x}$ 种，因两份之差是 $W_x\to Z$ 的特征。

## 二　小次数置换商

取 $\Gamma$ 在以下位置上的联合像 $P$，记 $p:\Gamma\to P$，$K=\ker p$：

* 各 $T_j$ 的下标与各 $W_x$ 的下标；
* 第三种块的每一枚自然字母，按 171 的 $\pi$ 搬运。

所有位置数 $t\ll L$。第一种块上 $K$ 的提升变换数至多 $\exp(O(l_x))$，第三种也一样，因其自然字母置换已为恒等。

在第二种块上有非交错简单群 $S_x$，线性变换给出其自同构，记这个读数为 $\phi_x$。当 $g$ 把 $x$ 送往 $y$，也用 $\phi_x(g)$ 指统一标架中的 $S_x\to S_y$ 同构。给定 $\phi_x(g)$ 后，该处仍至多 $\exp(O(l_x))$ 种提升变换，由 171 第二项的核阶界与第一节即得。

$K$ 在此处的作用正规于 $\Gamma_x$ 的像，后者包含全部内自同构 $S_x$。故 $\phi_x(K)$ 或为一，或含 $S_x$，分别称从商读取的块与须在核内读取的块。对前者，$\phi_x$ 在 $\Gamma_x$ 上降为 $P_x$ 的同态，像含 $S_x$，而且任一内部搬运 $\phi_x(g)$ 都只依赖 $p(g)$。对于原有 $T_j$，将其当作须在核内读取的块，$K$ 含整个 $T$，这里也记 $S_j=T_j$，允许交错群。

## 三　独立的简单读数

将 $K$ 在所有须在核内读取的块上的简单读数合在一起，得
$$
                         R\le\prod_x\operatorname{Aut}S_x .
$$
$R\cap\prod_x S_x$ 在每处投满 $S_x$，因为最后导群的像是 $S_x$，由 [Schreier 定理](https://web.mat.bham.ac.uk/D.A.Craven/docs/lectures/finitegroups2010.pdf#page=51)。按 [161 第一节](./sum-orbit-split.md) 的直积判别，此交是若干个整对角简单群 $S_\nu$ 的直积。$x$ 在第 $\nu$ 组时记其规定的识别为 $\theta_x:S_\nu\to S_x$。每个原有 $T_j$ 单独一组。

$\Gamma$ 搬运各组，组的置换由 $p(g)$ 唯一决定；再把组的下标作为位置加入 $P$，仍有 $t\ll L$，且 $K$ 不变。给 $g\in\Gamma$ 写
$$
           \beta_\nu(g):S_\nu\to S_{g\nu},\qquad
           \phi_x(g)=\theta_{gx}\,\beta_\nu(g)\,\theta_x^{-1}
                          \quad(x\in\nu).                            \tag{1}
$$

这是共轭对整对角的作用。各同构的简单群统一取同一抽象副本。由 160 对 $T$ 的估计与 156 的外自同构界，在第二种块处利用 $\log|S_x|\le c_x^2\log p_x$，得
$$
         \sum_\nu\log|\operatorname{Out} S_\nu|
          +\sum_x^{\text{须在核内读取}}\log|\operatorname{Out} S_x|
                 \ll L .                                            \tag{2}
$$

## 四　独立化时只扩大一枚小倍数

对每一组 $\nu$，在 $K$ 的真实局部资料中只保留该组涉及的提升变换（原有 $T_j$ 处即其自同构），取像 $\widehat D_\nu$。令 $D_\nu$ 是其中 $\beta_\nu$ 属于内自同构的子群。由 (1) 及第二节，
$$
       D_\nu\twoheadrightarrow S_\nu,\qquad
           \sum_\nu\big(\log m_\nu+\log[\widehat D_\nu:D_\nu]\big)
                      \ll L ,
$$
其中 $m_\nu$ 为上述满射核阶。这里 $g$ 在实际局部资料间的搬运给出 $D_\nu\to D_{g\nu}$ 同构，且搬运相应的核。余下所有局部位置在 $K$ 下的联合像 $D_0$ 的对数阶为 $O(L)$。因各组同时满到整份 $\prod_\nu S_\nu$，第一节的嵌入给出
$$
                K\le D_0\times\prod_\nu\widehat D_\nu,\qquad
                 [D_0\times\prod_\nu\widehat D_\nu:K]\le\exp(O(L)).
$$
即使同组有很多重复位置，仍只保留该组一份大的简单读数。这里没有断言额外加出的局部变换一定能在 $\Gamma$ 中同时发生。
