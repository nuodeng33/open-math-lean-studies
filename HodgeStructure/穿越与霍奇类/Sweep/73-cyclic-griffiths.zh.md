# 三维商上整个整 Griffiths 挠群及实际 Abel–Jacobi 挠读数

取[第 69 份](./69-cyclic-lattice.zh.md)的三组很一般有序标记，三个光滑射影曲线 $C_i$ 均为 $N$ 阶循环覆盖，分歧指数符号 $\pm1$，各有 $b_i\ge4$ 个分歧点。记
$$
     h=(b_1-2)(b_2-2)(b_3-2),\qquad
     F=\mathbb C(x_1,x_2,x_3,z),\qquad z^N=\prod_{i=1}^3 h_i(x_i).
$$
这里只主张工作手证。对任意光滑射影模型 $Y$，得到
$$
                 \operatorname{Griff}^2(Y)_{\rm tors}
                                \ \simeq\ (\mathbb Z/N)^h .           \tag{1}
$$
此群在 $\operatorname{Griff}^2(Y)$ 中分裂。对以下选定的一个光滑射影模型，$\mathrm{CH}^2(Y)_{\rm hom}$ 的挠子群也恰为同一群，它由经典 Abel–Jacobi 映射单射到 $J^2(Y)$。当 $N=2$ 时尤其得到
$$
          \mathrm{AJ}_Y\big(\mathrm{CH}^2(Y)_{{\rm hom},{\rm tors}}\big)
                                      =J^2(Y)[2].
                                                                    \tag{2}
$$
(2) 不声称已分类所有非挠循环的 AJ 值。既有方法可参看 [Schoen 关于 Griffiths 挠元的工作](https://doi.org/10.1007/BF01444739)和 [Schreieder 的研究](https://www.iag.uni-hannover.de/fileadmin/iag/homepages/schreieder/publications/Griffiths.pdf)。这里没有完成独立的优先权调查。

## 1　从整不分歧类取得循环

$\operatorname{Griff}^2$ 采用整同调类为零的整 Chow 类模代数等价。由 [Bloch–Ogus 正合列，见 Colliot-Thélène 与 Voisin 定理 2.7](https://arxiv.org/pdf/1005.2778#page=6)，
$$
 H^3(Y,\mathbb Z(2))\ \longrightarrow\
 H^3_{\rm nr}(F,\mathbb Z(2))\ \xrightarrow{\ \partial\ }\
 \mathrm{CH}^2(Y)/{\rm alg}\ \longrightarrow H^4(Y,\mathbb Z(2))
$$
正合。这里使用完整整格，不先作有理化。所有 Tate 周期同时固定。故 $\partial$ 使整不分歧群模整全局像恰为 $\operatorname{Griff}^2(Y)$。代入[第 72 份式 (1)](./72-cyclic-all.zh.md)，$c=2$、$I/I^2=\mathbb Z/N$，证明 (1)。

这些方向的输入也可逐份指明。对每份曲线的 $b_i-2$ 个边坐标各选一条，取[第 70 份第 2 节](./70-cyclic-trace.zh.md)中值为 $u=g-1$ 的 $\lambda(u)$，经 $\partial$ 得到整同调为零的循环模代数等价。它有精确阶 $N$。全部组合给 $h$ 份直和生成元。所用几何代表存在性来自上述正合列，还没有把循环逐个展开成方程。若只从曲线乘积的整全局类取一次迹，所在整格为 $I^3$，这些生成元都会被漏掉。

任一阿贝尔群的挠子群是纯子群，其为有限群时是直和因子。此处也可直接看出。令 $T$ 为 (1)，则 $T\cap N\operatorname{Griff}^2=0$，因为 $Nx$ 若挠，$x$ 也挠，而 $NT=0$。因此 $T$ 嵌入模 $N$ 的总群。$\mathbb Z/N$ 对自身是内射模，由 Baer 判据，任一理想 $d(\mathbb Z/N)$ 上的线性函数由 $d$ 的像决定，该像被 $N/d$ 杀掉，故等于 $d$ 乘某元素。这给每个坐标的延拓和群收缩。

## 2　选择一个没有额外三次上同调的模型

记 $Z=C_1\times C_2\times C_3$，$H_3=\ker(G^3\to G)$，$Y_0=Z/H_3$。商在至多一个坐标为分歧点的开部上光滑，因为动作自由。设 $D_0$ 为至少两个坐标为分歧点的闭集的像。在一般的两点交曲线上，余下的一份曲线被整个剩余群作商，故对应支撑的底是射影直线。三点交在有限多个点。

可取与坐标边界相容的光滑射影环面型解消 $Y\to Y_0$。解释其几何范围。在恰有 $k$ 个分歧坐标的地方，稳定子是这 $k$ 份中的和零子群，局部参数上按各份的 $\pm1$ 角色作对角作用。故为正象限的有限商环面型模型乘以横向光滑坐标。标记使坐标射线没有置换，沿每份曲线的单值只由环面平移给出。可用[严格环面型嵌入的射影细分](https://intlpress.com/site/pub/files/_fulltext/journals/mrl/1997/0004/0003/MRL-1997-0004-0003-a011.pdf#page=2)，只在非光滑锥内部或它们的非光滑面上作星形细分。具体从一份最高重数单纯锥的半开平行多面体取非零格点，沿其原始射线细分包含该点最小面的所有锥。非零系数均小于一，故每个被细分的极大锥都用更小重数的锥替代。对最大重数及该重数的锥数下降，至全部光滑。可再作光滑星形细分使 $D_0$ 的逆像为正规交叉除子。

在三点交上方的例外曲面是射影环面簇，故有理。支配两点交曲线的例外曲面在该曲线开部上是一般纤维为 $\mathbb P^1$ 的曲面。相邻轨道给出截面，因为局部扇没有置换，改变平凡化时只作环面平移。故在有理底上也是有理曲面。记 $D$ 为全部逆像的约化支撑。每份除子分量 $D_j$ 都满足 $H^1(D_j,\mathbb Q)=0$。

由带支撑的最低权或正规交叉 Mayer–Vietoris，
$$
      \operatorname{im}\big(H^3_D(Y,\mathbb Q)\to H^3(Y,\mathbb Q)\big)
          =\sum_j j_*H^1(D_j,\mathbb Q)(-1)=0.
$$
所以 $H^3(Y,\mathbb Q)$ 注入删去 $D$ 的开部，再由自由有限覆盖注入 $Z$ 上相应开部的有理上同调。后一拉回也来自完整的 $H^3(Z,\mathbb Q)$，用商映射闭图即可。由于拉回后对 $H_3$ 不变，Künneth 的 $(2,1,0)$ 及其置换都为零，只有 $M^{H_3}$ 可能出现，其维数为 $(N-1)h$。第 72 份已经在泛点实现这整个秩，故
$$
           b_3(Y)=(N-1)h,\qquad N^1H^3(Y,\mathbb Q)=0 .
$$
后一式也直接由此维数和整泛点像的秩相等得到。

## 3　实际 Chow 挠元与周期

代数等价于零的 Chow 子群可除，因为它由光滑射影曲线的零次除子类群在对应下的像生成。每个这样的对应从该曲线的一次上同调到 $H^3(Y)$ 的像都有真支撑，故由第 2 节为零。由 AJ 的对应相容性，代数等价于零的子群被 AJ 杀掉。另一方面，余维二时 AJ 在同调为零的 Chow 挠元上单射，这里用到 [Bloch 挠映射与 Merkurjev–Suslin 定理](https://www.cambridge.org/core/journals/forum-of-mathematics-sigma/article/on-blochs-map-for-torsion-cycles-over-nonclosed-fields/65A5FB842FB89629FED3B7BB8D603CA8)。因此该代数等价子群无挠。由可除性，(1) 的每个生成元均有实际整 Chow 挠元提升。取任一代表 $z$，将 $Nz$ 在代数等价子群内除以 $N$，再从 $z$ 减去所得类即可。无挠性给唯一性，故在这个模型上整个同调零 Chow 挠部恰为 (1)。

当 $N=2$ 时，$b_3(Y)=h$，中间雅可比的全部二挠点恰有 $2^h$ 个。单射和基数给 (2)。当 $N>2$，本方法只给 $J^2(Y)[N]$ 中一份同构于 $(\mathbb Z/N)^h$ 的子群，不宣称为整个 $N$ 挠群。

## 4　与有理霍奇猜想的界限

三维光滑复射影簇的有理霍奇猜想本来已由硬 Lefschetz 与除子的 $(1,1)$ 定理解决。这组例子区分的是真正的整代数循环、整全局上同调与整不分歧上同调之间的格。当其挠部张量有理数时等于零，无法由此推出高维未知有理霍奇方向的存在或不存在。
