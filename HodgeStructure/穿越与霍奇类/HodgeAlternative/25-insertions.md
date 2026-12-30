# 单点纤维上的任意凝聚层怎样改变置换角色

继续用[第二十二份](./22-character.md)的 $Z_n,\mathcal B,\mathcal P$。本篇把给结构层的计算推广到 $G_0(Z_n)$ 全体。取普通凝聚虚类 F，记
$$
         \chi_F(l)=\operatorname{Tr}_{\mathfrak S_n}
                R\Gamma\big(Z_n,F\otimes\mathcal P
                               \otimes(\det\mathcal B)^{-l}\big)
$$
为置换群虚特征标。每个圈型的值从整数 l 唯一延拓为有理系数多项式。以 $h_\lambda=\prod_i h_{\lambda_i}$ 记完全对称函数的乘积，同时看成相应 Young 子群平凡表示诱导的 Frobenius 特征标。

**结论。** $F\mapsto\chi_F(0)$ 将 $G_0(Z_n)$ 同构到 $\mathfrak S_n$ 的整虚表示环的加法群。若 $\chi_F(0)=h_\lambda$，$\lambda=(\lambda_1,\ldots,\lambda_r)$，则在一枚圈长为 $j_1,\ldots,j_k$ 的置换上，
$$
            \chi_F(l)(\sigma)
              =\sum_{\{I_i\}}
                 \prod_{i=1}^r(1+\lambda_i l)^{|I_i|-1}.          \tag{1}
$$
和遍历将 k 个**有标号**的圈分到 r 个**有标号**的非空盒子中的所有分法，要求 $\sum_{u\in I_i}j_u=\lambda_i$。即使某两盒容量相同也不再除以二。各分拆的 $h_\lambda$ 组成整基，故可逐个整数系数相加。

## 一　支撑版的等价

设 $Y_n=\operatorname{Hilb}^n(\mathbb C^2)$。用 [Haiman 推论 5.2、命题 5.5](https://math.berkeley.edu/~mhaiman/ftp/vanishing/van.pdf#page=26) 的 BKR 等价及逆。
两方向的核都支撑在等谱对应上，故限制为支撑于 $Z_n$ 的复形和支撑于有序原点的等变复形之间的等价。按支撑理想幂过滤，两边的带支撑 K 群分别是 $G_0(Z_n)$ 与整虚表示环。原点一侧取全局截面即忘掉坐标作用，对应的等价恰为 $R\Gamma(\mathcal P\otimes-)$。这证明第一条。整基断言亦可从 Young 规则看出，$h_\lambda$ 到不可约特征标的变换矩阵按支配序三角且对角为一。

以下还要用两处相容性。第一，任一普通 $G_0(Z_n)$ 类可提升成平面坐标缩放环面 T 的等变虚类。只需在有序原点对每个表示取平凡 T 作用，逆核自带 T 线性化，支撑过滤也是等变的。第二，若另有光滑基 U，则可取以上核的两份外积再外乘 U 的恒等核，正逆卷积仍为恒等。支撑版因此给出
$$
 G_0(U\times Z_n^2)\cong
            G_0(U)\otimes_{\mathbb Z} R(\mathfrak S_n)^{\otimes2}.  \tag{2}
$$
右边用到两个有限群都在 U 上平凡作用，故按不可约表示直和分解。特别是左边每个类都是有限多个外积类的整数和，允许 U 非完备。

## 二　从双分次变换取极限

记升降幂和次数的算子
$$
       D=\frac12\sum_{i,j\ge1}
           \left((i+j)p_i p_j\partial_{p_{i+j}}
                         +ij p_{i+j}\partial_{p_i}\partial_{p_j}\right).
$$
它在 $s_\lambda$ 上的特征值为 $n(\lambda')-n(\lambda)$。核验如下。把 $p_\nu$ 看作圈型 $\nu$，左乘所有换位的和，或把一个圈拆成两个，或把两个圈合成一个。按有序的 i、j 求和就得到 D，二分之一消去重复。换位和在不可约表示 $\lambda$ 上的标量是各格子列号减行号之和。也可在 $(\mathbb C^M)^{\otimes n}$、$M\ge n$ 上用 Schur–Weyl 对偶直接计算。令 $E_{ij}$ 在各位置加总，则 $\sum_{ij}E_{ij}E_{ji}$ 是 $Mn$ 倍恒等加两倍换位和。在最高权向量上将升算子移到右边，得到 $\sum_i\lambda_i(\lambda_i+M+1-2i)$。减去 $Mn$ 再除二恰为上述特征值。

取 F 的 T 等变提升。双分次特征标中，张 $(\det\mathcal B)^{-l}$ 的作用为 $\nabla^{-l}$。为说明它适用于任意凝聚类，可以在 T 的角色分式域上计算。此时 $G_0^T(Z_n)$ 由单项式理想固定点处的类张成。确实，$Z_n$ 可按包含原点极大理想 n 次幂的理想嵌入一张带 T 作用的 Grassmann 簇。再作 Plücker 嵌入，按非零权坐标的集合分层。除固定点外，各层上有两个不同权的处处非零坐标，它们之比使一枚非平凡角色在该层的等变群上等于一。局部化正合列给出张成。在固定点处，Procesi 纤维的 Frobenius 级数为变换过的 Macdonald 多项式，而 $\det\mathcal B$ 的纤维权恰为 $\nabla$ 的特征值，见[同文式 (72)、命题 3.4、式 (108)](https://math.berkeley.edu/~mhaiman/ftp/vanishing/van.pdf#page=16)。

如第二十二份先专化 $t=q^{-1}$。令 $S_q$ 将 $p_i$ 送到 $p_i/(1-q^i)$。在这个专化上 $\nabla^{-l}$ 的作用就是
$$
             S_q\exp(-l\log(q) D)S_q^{-1}.
$$
该专化可行，因为专化后的 Macdonald 基仍是一组基。令正实 q 趋一。在任一固定次数上，指数内共轭后的算子有极限
$$
    -l\log(q) S_q D S_q^{-1}
       \ \longrightarrow\
        l A,\qquad A=\frac12\sum_{i,j\ge1}
                           \frac{(i+j)^2}{ij}p_i p_j \partial_{p_{i+j}} .
$$
确实，拆分项多出 $(1-q^{i+j})/((1-q^i)(1-q^j))$，合并项多出其倒数。因此即使 $S_q$ 本身有极点，共轭后的指数仍有极限。原来的等变 Euler 特征标为有限 Laurent 多项式，遂得
$$
                          \chi_F(l)=\exp(l A)\chi_F(0) .             \tag{3}
$$

## 三　整基上的盒子公式

A 是导子，故指数保持乘法。对 $h_d$，初值在所有 d 的圈型上都是一。按 Frobenius 规则，若某函数在每个 k 圈置换上仅取决于 k，值为 $f_k$，则 A 的结果在该处为
$$
           \left(\sum_{u<v}(j_u+j_v)\right) f_{k-1}
                    =d(k-1)f_{k-1}.
$$
这是拆分项改写到带圈型分母 $\prod_j j^{m_j}m_j!$ 的系数所得。故 (3) 在这份初值下的解是 $f_k(l)=(1+d l)^{k-1}$。最后相乘，并用诱导角色的分圈规则，正是 (1)。
