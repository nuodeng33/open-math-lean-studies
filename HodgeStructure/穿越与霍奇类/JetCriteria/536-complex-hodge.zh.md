# 536　任一有理霍奇类都能使一张真实二盖的整份反号拉回保型

用[第 535 页](./535-complex-plane.zh.md)。以下 $X$ 是任意光滑连通复射影簇，$0\ne\alpha\in H^{2p}(X,\mathbf Q)$，$p\ge1$。不假定 $\alpha$ 有代数来源。$H=H^1(E)$，$E$ 总是同一张四次椭圆。记 $b_1,b_2$ 的对偶基为 $\lambda_1,\lambda_2\in H$。

## 一　一般输入

取
$$
               Y=X\times\mathbf P^1\times E,\quad
                    \beta=\alpha\boxtimes[\mathrm{pt}],\quad
                          q=p+1,\quad N=2q+1 .
$$
则 $3\le N<2\dim Y$。令
$$
                   A:H(-q)\to H^N(Y),\qquad A\lambda=\beta\boxtimes\lambda .
$$
它是有理线性单射，且 $\beta^2=0$。因此 $x_i=A\lambda_i$ 满足 $x_1x_2=0$。第 535 页的顶积输入直接取零。故在 $Z=Y\times\bar Y$ 上有一枚约化不可约丰沛除子，避开实对角，整个补集上的连通复二盖 $V$、光滑截面 $\sigma$ 及一份实际有理代数循环，给出
$$
     \Psi:H(-q)\xrightarrow{\ \simeq\ } H^N(V)^- ,
      \qquad
           \sigma^*\Psi(\lambda)=\alpha\boxtimes[\mathrm{pt}]\boxtimes\lambda .
                                                                           \tag{1}
$$
反号在 $N$ 以下全为零，$H^N(V)^-$ 二维且纯。$\Psi$ 是混合霍奇结构同构，因为来自实际图。于是
$$
   \boxed{\ \sigma^*:H^N(V)^-\to H^N(Y)
              \text{ 为霍奇态射}\quad\Longleftrightarrow\quad
                           \alpha\text{ 为霍奇类}.\ }                   \tag{2}
$$
确实以任一非零 $(1,0)$ 向量代入检验，张量的不同型不能彼此消去。这个等价对任意一份上述构造成立。未预设 $\sigma$ 是代数映射，亦不声称其在所有正号或所有其它次数上保型。

## 二　中次输入不用射影直线

更一般地，若 $\alpha^2$ 已知代数，直接取
$$
                        Y=X\times E,\qquad q=p,\qquad N=2p+1
$$
也成立，在 (1) 中删去 $[\mathrm{pt}]$。核对顶积条件。$x_1x_2$ 是 $\alpha^2$ 与 $E$ 上点类的外积至非零有理倍。$\eta\boxtimes\eta$ 本身没有被当成 $(1,1)$ 类。所需的两个辅助椭圆是由 $E\times\bar E$ 给出。具体在 $E\times\bar E\times E$ 上从第一份或第二份取一次对角对应，用 $J$ 的图再复合，沿实对角给出恒等、共轭、四阶旋转及其与共轭之积对 $H$ 的作用。由 $J^2=-1$、共轭的两条有理特征线及反交换，这些算子张满整个二维空间的有理矩阵。故可在两个辅助位置分别取得 $\lambda_1\boxtimes\eta$、$\lambda_2\boxtimes\eta$。在 $E\times\bar E$ 的同一底上相乘，再乘 $X$ 端的 $\alpha^2$，即第 535 页要求的实际交积。余下照用该页。

特别 $\dim X=2p$ 时无须关于 $\alpha$ 的任何额外条件，因 $\alpha^2$ 在顶次。此时 $N=\dim Y$。若 $\int_X\alpha^2\ne0$，有非退化的交数公式
$$
       \int_Y \sigma^*\Psi(\lambda)\smile \sigma^*\Psi(\mu)
                   =\left(\int_X\alpha^2\right)\int_E\lambda\smile\mu .
$$
若 $\alpha$ 是非零有理本原 $(p,p)$ 类，该数因霍奇–黎曼双线性关系非零。对任意正极化可按硬 Lefschetz 在有理霍奇分解中先讨论这一情形。

## 三　真正的代数性还差哪一件事

在这两种设置中，$\sigma^*\Psi$ 能否由 $E\times Y$ 上余维 $q+1$ 的有理代数循环实现，**等价于** $\alpha$ 的代数性。已知 $\alpha$ 代数则乘入对应的射影直线点类和 $E$ 的对角，对曲线一次作投影即可。反向，若有这样的循环，曲线端及 $Y$ 的 $E$ 端都取一次投影，得到的双一次系数正是 $\beta$ 乘恒等对应的一次部分。再与椭圆一次对角相乘并沿两曲线推前，因其自交为 $-2$，除以非零倍数即得 $\beta$。有射影直线时再沿它推前取回 $\alpha$。

这里已经把实际闭图、最小秩与整份保型同时做出来。剩下的是沿实截面得到的**这枚**保型单射的代数实现。直接沿二盖取迹会把它的反号部分消去，并未解决这一点。
