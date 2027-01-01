# 由一张线性子空间得到 $l$ 份循环及每条行列式线

接[第 62 份](./62-cyclic-model.zh.md)。这一份适用于所有互异支点和所有奇素数 $l$。只在构造中使用已知的有限循环覆盖和 Fermat 线性空间，不预设行列式方向已经代数。

## 1　常数相位

记 $N=2p$，用次数至多 $N$ 的多项式的射影空间表示 $\operatorname{Sym}^N\mathbf P^1$，在无穷远齐次化。设
$$
 T(t)=\prod_{j=0}^p(t-a_j)(t-b_j),\qquad
 \Lambda_{+,j}=\frac{P(a_j)}{T'(a_j)},\qquad
 \Lambda_{-,j}=\frac{P(b_j)}{T'(b_j)} .
$$
插值给唯一关系 $\sum_{j,\pm}\Lambda_{\pm,j}=0$。取线性 $p$ 维子空间
$$
 H_0=\{ \Lambda_{+,j}+\Lambda_{-,j}=0,\quad 0\le j\le p\}.
$$
它由 $P_j=T(t)/((t-a_j)(t-b_j))$ 张成，无基点。故一般 $P$ 有 $N$ 个不同根并避开所有支点。

对有限态射
$$
        \pi:X=C^N\longrightarrow\operatorname{Sym}^N\mathbf P^1
$$
在上述开集有
$$
       \Big(\prod_i y_i\Big)^l
         =\prod_j\frac{P(a_j)}{P(b_j)}
         =\prod_j\frac{-T'(a_j)}{T'(b_j)}\ne0 .
$$
将右端固定一份 $l$ 次根。按 $\prod_i y_i$ 相对于这份根的比值 $u\in\mu_l$ 分成 $l$ 份，取每份约化闭包的基本循环 $W_u$。各自非空，甲板群在这些份之间传递。现在允许一份含几个不可约分量。由于 $\pi$ 有限平坦，且在该开集上 étale，$\pi^*[H_0]=\sum_u[W_u]$，无重数。令 $\theta_i$ 为第 $i$ 槽的点类。由含固定根的超平面
$$
   \pi^*\mathcal O(1)\ \text{的首陈类为}\ l\sum_i\theta_i .
$$
甲板群保持各 $\theta_i$，所以每份都有
$$
   \deg_L W_u=(2p)!\,l^{p-1}h^p,\qquad
   \int_{W_u}\prod_{i\in I}\theta_i=p!\,l^{p-1}\quad(|I|=p).
                                                               \tag{1}
$$

## 2　同一个有限商

取 Fermat 超曲面及其有限映射
$$
  F=\{\sum_{j,\pm} z_{\pm,j}^l=0\}\subset\mathbf P^{2p+1}
   \longrightarrow\mathbf P^{2p},\qquad \Lambda_{\pm,j}=z_{\pm,j}^l .
$$
设 $Q$ 是 $\mathbf P^{2p}$ 在
$$
              w^l=\prod_j\Lambda_{+,j}/\Lambda_{-,j}
$$
所定义的函数域扩张中的正规化。扩张次数为 $l$，因一份坐标超平面上右端赋值为一。$Q$ 同时为以下两个有限群商。

* $X$ 上取 $\mu_l^N\rtimes\mathfrak S_N$ 中全部甲板因子积为一的核。$w$ 为 $\prod y_i$ 乘一个固定常数。
* $F$ 上取 $\mu_l^{N+2}/\mu_l$ 中正槽乘积比负槽乘积为一的核。$w=\prod_j z_{+,j}/z_{-,j}$。

确实，两个完整群的商都是 $\mathbf P^{2p}$，相应的核指数均为 $l$。算得的中间函数域相同，且有限正规商由此唯一确定。

$Q$ 中 $H_0$ 上的一般点按 $w$ 取值分成 $l$ 份，各份的闭包为 $R_u$，与上面的相位相配。$X$ 上一般逆像给 $W_u$。固定 $\rho^l=-1$，$F$ 上一般逆像的闭包为如下线性 $p$ 维空间之和
$$
  \Pi_t=\{z_{+,j}=\rho t_j z_{-,j}\},\qquad
  t\in\mu_l^{p+1},\qquad \prod_j t_j=u ,
$$
其中一次性调整 $u$ 的原点使标记吻合。

解释转移的上同调含义。由有限映射的高阶直像消失及有理平均，有限群商的有理上同调拉回同构到不变部。不变部上的 Poincaré 配对非退化，因为可在对偶变量上平均，顶次积分按次数缩放。于是 $Q$ 上也有非退化配对。以此定义 $R_u$ 的对偶类。其拉回恰为上面各自约化逆像的对偶类。两者都不变，故只需与拉回类配对，而基本循环推前等于商映射次数乘 $R_u$，因其一般点落在自由轨道内。这个论证不假设 $Q$ 处处光滑。

## 3　每个非平凡特征都非零

设 $s$ 为 $t_j=1$ 的个数。$\Pi_t$ 与 $\Pi_1$ 在 $F$ 内交于 $\mathbf P^{s-1}$，$s=0$ 时为空。线性空间干净相交，沿交集的超额丛总陈类为
$$
  \frac{(1+v)^{p+1}}{1+lv}\,\frac{1}{(1+v)^{p+1-s}}
     =\frac{(1+v)^s}{1+lv},
$$
其中 $v$ 是超平面类。第一项来自 $\Pi_1\subset F$ 的法丛，第二项除去交集在 $\Pi_t$ 内的法丛。因此含自交在内
$$
           [\Pi_1]\cdot[\Pi_t]=\frac{1-(1-l)^s}{l}.
$$
对 $1\le\nu<l$ 用权重 $(\prod t_j)^\nu$ 求和。常数项消失，余项逐槽分解为
$$
  -\frac1l\left((1-l)+\sum_{t\ne1}t^\nu\right)^{p+1}
       =-\frac{(-l)^{p+1}}{l}\ne0 .
$$
由同一有限商的单射，$X$ 上 $\sum_u u^\nu [W_u]$ 也非零。它在每槽均有同一个非平凡特征，故全部槽一次。又因整份循环在坐标置换下不变，它落在相应行列式线上。$l-1$ 份非零特征于是给出[第 62 份](./62-cyclic-model.zh.md)的全部 $\mathcal D_\mathbb C$。

特别，所有差 $[W_u]-[W_1]$ 的有理张成恰为 $\mathcal D_\mathbb Q$。单份 $[W_u]$ 在每条行列式线上均有非零投影，且扣去共同平均项便在 $\mathcal D_\mathbb Q$ 内。这里无需用数值等价代替上同调等价。
