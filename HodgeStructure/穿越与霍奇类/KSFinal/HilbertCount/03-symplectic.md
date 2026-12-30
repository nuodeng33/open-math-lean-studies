# 单个余维也严格超过一半，差额由二十维辛群精确计数

在[同一张非常一般 K3 的积](../Anchor/05-hilbert.md) $W=\prod_iY^{[n_i]}$ 上，按余维 $p$ 分别记 $P_{\mathbf n,p}$、$Q_{\mathbf n,p}$ 为偶数、奇数个本原槽的有理霍奇张量维数，$a_{\mathbf n,p}$ 为实际有理代数类维数。对 $0\le p\le2\sum n_i$ 无条件有
$$
               a_{\mathbf n,p}\ \ge\ P_{\mathbf n,p}\
                 >\tfrac12(P_{\mathbf n,p}+Q_{\mathbf n,p}).
\tag{6}
$$
特别地，即使每个点数每个余维都严格多于一半，单靠这一事实仍没有分离行列式方向。这里给出精确的正系数公式。

## 一　从二十一维的负行列式分支到二十维辛群

记 $U$ 为紧辛群 $\mathrm{USp}(20)$ 的标准复表示。给每个部件标号 $\alpha=(i,j)$，$j\ge1$，取一份 $U_\alpha=U$。另取一份额外的 $U_0$。在全部 $\boldsymbol m=(m_\alpha)$ 中只允许有限支撑。定义
$$
  R(\mathbf x)
     =\sum_{\ell\ge0,\ \boldsymbol m}
        \dim\left(\operatorname{Sym}^{\ell}U_0
            \otimes\bigotimes_{\alpha}\operatorname{Sym}^{m_\alpha}U_\alpha
                                                \right)^{\mathrm{USp}(20)}
                            \ \prod_\alpha x_\alpha^{m_\alpha}.
$$
额外槽权重为零，但每一份系数仍有限。辛不变量由两两缩并生成，额外槽内部的配对因对称性为零，故 $\ell>\sum m_\alpha$ 时不贡献。亦可用辛群标准模各对称幂不可约及最高权得到。关于辛不变量可参考[第一基本定理](https://arxiv.org/abs/1207.5889)。

取 $x_{i,j}=z_i^j t^j$。则
$$
 \sum_{\mathbf n,p}(P_{\mathbf n,p}-Q_{\mathbf n,p})\,\mathbf z^{\mathbf n}t^p
   =R(\mathbf x)\prod_{i,j\ge1}
     \frac{1}{(1-z_i^j t^{j-1})(1-z_i^j t^{j+1})(1-z_i^{2j}t^{2j})}.
\tag{7}
$$
其中 $i$ 恒遍历所给有限个因子。

证明在[负分支积分](./01-signed.md)中保留每个部件及余维的标记。每部件有单位、点、极化三份 Tate 槽，余维分别为 $j-1,j+1,j$。本原负分支固定的负一与极化上的正一合并给出 $(1-x_{i,j}^2)^{-1}$，因此只需剩余十对共轭角度的积分。辛群的 Weyl 密度正比于 $\prod\sin^2\theta_i\prod_{i<j}(\cos\theta_i-\cos\theta_j)^2$，见 [Katz–Sarnak，第五章](https://web.math.princeton.edu/~nmk/RMFEM.pdf#page=123)。两密度之比正比于
$$
                    \prod_j(2-2\cos\theta_j)^{-1}=\det(I-g)^{-1}.
$$

比例常数恰为一。确实先用 $0<u<1$ 的 $\det(I-u g)^{-1}$，它的积分为一，因为正次数单个对称幂没有辛不变量。对 $1/2\le u<1$，有
$$
           |1-u e^{i\theta}|^2\ge u(2-2\cos\theta).
$$
故积分可由常数倍 $\det(I-g)^{-1}$ 支配，这在辛测度下可积。令 $u\uparrow1$ 得到归一化。同样在每个固定多重次数下展开剩余的共轭角度因子后，有限的角色组合有界，仍可逐系数令 $u\uparrow1$，得到恰为 $R$ 的系数。这证明 (7)。

## 二　严格正性

把 $U_0$ 与每个 $U_\alpha$ 的辛配对看作不变量多项式。它们代数独立，因为可把第零向量固定为非零，再独立改变各其余向量的读数。因此 $R$ 逐系数至少是 $\prod_\alpha(1-x_\alpha)^{-1}$。只保留 $j=1$ 的槽就能在给定点数下得到任一允许余维。事实上每个点数单位可以贡献余维零、一、二中的任何一个。于是 (7) 的每个目标系数都正。结合所有偶词的实际代数性得到 (6)。

这给出的是两个计数的联系，没有给出把一份奇行列式变成偶配对的代数对应。若要在几何上解释右侧，可用一张非常一般的十维主极化阿贝尔簇及其一次上同调。辛 Hodge 张量的维数正给这些辛不变空间的维数，各份可由极化缩并及对角线实现。相应对称投影在一次槽上须计入奇次数置换符号。权重为零的槽是额外的一份表示标签，并非零维阿贝尔簇。
