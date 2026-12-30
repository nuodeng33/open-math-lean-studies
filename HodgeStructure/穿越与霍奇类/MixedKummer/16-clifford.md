# 七条带标量修正的 Clifford 箭头仍有六个因子二

本篇是格上的手证，为[下一份的曲线乘积](./17-curves.md)准备。特别允许四维表示与重数空间之间的整格不分解。

设 $V$ 是二进整数环 $\mathbb Z_2$ 上秩四的自由模，配备一份幺模交替型。把二向量用该型转为自同态。设 $\mathcal J$ 为一族 V 上的整自同态，模二后的线性张成是
$$
     \mathcal T=\{\,s\in\textstyle\bigwedge^2\bar V:
                         s\text{ 与交替型收缩为零}\,\}.
$$
横线表示模二。这里 $\bar V$ 上的交替型用来识别 $\bar V$ 与其对偶。$\mathcal T$ 维数五，含恒等自同态。允许取整线性组合，因而可取一枚模二为恒等的 $J_0$，它在 V 上可逆。

给七个循环标号的有理二进向量空间 $M_i$。每处任取格
$$
                        L_i\subset V_{\mathbb Q_2}\otimes M_i .
$$
给定 $C_i:M_i\to M_{i+1}$ 及对每个 $J\in\mathcal J$ 的 $D_{i,J}:M_i\to M_{i+1}$，假设
$$
    (J\otimes C_i)L_i\subset L_{i+1},\qquad
    (J\otimes C_i-1\otimes D_{i,J})L_i\subset 2L_{i+1}.              \tag{1}
$$
所有标号模七。各 $D_{i,J}$ 彼此无需相容。

**结论。** 若所有 $\dim M_i\le3$，则
$$
                 \operatorname{tr}(C_7\cdots C_1)\in 2^6\mathbb Z_2. \tag{2}
$$
若至少六处维数至多二、余一处任意，(2) 也成立。这里的目标是六个二，后面的七槽系数正好需要这一门槛。

## 一　单条箭头不带因子二时

取格 $U_i\subset M_i$ 为 $L_i$ 在 V 任一整基下所有系数的整张成，与基无关。由 (1) 用 $J_0$ 得 $C_i U_i\subseteq U_{i+1}$，再得 $D_{i,J} U_i\subseteq U_{i+1}$。记
$$
          B_i=\operatorname{im}(L_i\to\bar V\otimes\bar U_i)
                                  \subset\operatorname{Hom}(\bar V,\bar U_i).
$$
将张量写成映射用的是交替型，$\mathcal T$ 中各 J 自伴，故 J 在源上右乘。$B_i$ 中各映射的像加起来张成 $\bar U_i$。

删去标号，(1) 给每个 $J\in\mathcal T$ 一份 D，满足
$$
                             \bar C z J = \bar D z
                                 \qquad(z\in B).                     \tag{3}
$$
这里随意选 J 的整线性组合提升并对 D 取同样组合，(3) 只使用模二结果。

对 $0\ne k\in\bar V$ 有 $\mathcal T k=k^\perp$。取以 k 起始的辛基，恒等映射给出 k，另一双曲平面的任一基向量与 k 的对偶作外积即可给出该基向量。故当 $k\in\ker z$ 时，(3) 迫使 $\bar C z$ 消去 $k^\perp$。若 z 的核至少二维，这就迫使 $\bar C z=0$。特别是源重数维数至多二时 $\bar C=0$。

称 $\bar C_i\ne0$ 的位置为例外位置。假设该处重数维数至多三。由上述论证，可取一枚 $z\in B_i$ 使 $\bar C_i z\ne0$，且 z 秩恰为三，因此满射，$\ker z=\langle k\rangle$。写
$$
             \bar C_i z=m\otimes\ell,\qquad
                  0\ne m\in\bar U_{i+1},\quad \ell=(k,-).
$$
特别是 $\bar C_i$ 秩一。此时 (3) 还给出
$$
        B_i=\langle z\rangle,\qquad
         B_{i+1}\ \supset\ \{m\otimes v:v\in\ell^\perp\}.            \tag{4}
$$
后式中的 v 用作协向量。它直接来自 (1) 的第一条及 $\ell\mathcal T=\ell^\perp$。

为证前式，取 $z'\in B_i$，写 $\bar C_i z'=m\otimes\ell'$。对任意使 $\ell J=0$ 的 J，由 z 满射知 $\bar D=0$，故 $\ell'J=0$。这样的 J 的共同左核恰为 $\langle\ell\rangle$，因为可取 k 与另一双曲平面的两份基向量分别作外积，两枚秩二算子的核交为 $\langle k\rangle$。减去相应的 z 倍数后可设 $\ell'=0$。于是全部 $\bar D z'=0$，而 $\bar D z=m\otimes\ell J$ 的共同核是 $\langle k\rangle=\ker z$，故 $\bar D$ 的共同核为零，得 $z'=0$。这证明了 (4)。

## 二　从例外位置到下一个例外位置

这一节假定所有重数维数至多三。由 (4)，两个例外位置不可能相邻。在非例外位置，$\bar C_i=0$，(3) 及 $B_i$ 的张成性也给 $\bar D_{i,J}=0$。于是
$$
       A_i=C_i/2,\qquad E_{i,J}=D_{i,J}/2
$$
都在 U 格之间整，且由 (1) 得
$$
                  (J\otimes\bar A_i+1\otimes\bar E_{i,J})B_i
                                     \subset B_{i+1}.               \tag{5}
$$
以下用 $\bar V$ 上的向量而非协向量，按交替型识别两者。

设 i 是例外位置，下一例外位置是 $i+r$，其中 $r=2$ 或 $3$。断言
$$
                    \bar A_{i+r-1}\cdots \bar A_{i+1}\bar C_i=0 .   \tag{6}
$$
由 (4)，$B_{i+1}$ 含全部 $v\otimes m$，其中 v 遍历一固定超平面 P。末端 $B_{i+r}$ 却只有一维。

若 $r=2$ 且 $\bar A_{i+1}m\ne0$，在末端重数空间取一枚将该像读为一的泛函。对 $v\otimes m$ 用 (5) 后再用此泛函，得到
$$
                             v\mapsto (J+c I)v\quad(v\in P)
$$
其中 c 是某个标量。可取 J 平方零、秩二、核不包含在 P 中。只须取一枚不在 P 内的非零向量，补成拉格朗日平面的基，两枚基向量作外积即可。于是无论 c 为何，限制到 P 的秩至少二，与末端一维矛盾。

若 $r=3$ 且 $\bar A_{i+2}\bar A_{i+1}m\ne0$，同理取末端泛函。在两步中分别用 $J,K\in\mathcal T$，按 (5) 展开再用末端泛函，所得映射为
$$
                       v\mapsto (KJ+aJ+bK+cI)v\quad(v\in P) .
$$
三个标量可以依赖 J、K。下面说明可以预选 J、K，使所有这类映射的秩都至少二。

取一份辛基 $e_1,f_1,e_2,f_2$，先令 $J=e_1\wedge e_2,\ K=f_1\wedge f_2$。直接计算有
$$
               J^2=K^2=0,\qquad JK+KJ=I .
$$
将 J 的像与 K 的像以 J、K 的互逆非零部分识别，得 $\bar V=\mathbb F_2^2\otimes\mathbb F_2^2$，J、K 就是第一因子上的两个非对角矩阵单位。故 $KJ+aJ+bK+cI$ 的第一因子总是非零矩阵。当它不可逆时，核必为 $L\otimes\mathbb F_2^2$，L 是第一因子的一条线。

取由两个因子的非退化双线性配对给出的协向量，其核超平面不包含任何这样的二维核。辛群在非零协向量上传递，因此可同时共轭 J、K，使这一超平面变成给定 P，且 J、K 仍属 $\mathcal T$。此时任一上式的核与 P 相交维数至多一，得到矛盾。故 (6) 也在 $r=3$ 时成立。

## 三　七步计数

若至少六个重数空间维数至多二，由第一节已有六枚 $C_i$ 在相应 U 格上被二整除，其余箭头也整，得到 (2)。以下假设全部维数至多三。

记例外位置数为 b。若 $b\le1$，结论已得。否则由 (4) 知 $b=2$ 或 $3$。按例外位置切开环。每段从一枚例外箭头开始，后接直到下一枚例外之前的所有普通箭头。普通箭头本身总共给 $7-b$ 个因子二。把这些因子提出后，每个长度为二或三的段还由 (6) 再给至少一个二。

若 $b=2$，两段中至少一段长度至多三，得到至少六个二。若 $b=3$，段长必为二、二、三，得到至少七个二。计算时可将迹循环移动至任一段的起点，重数空间维数不同时仍可用矩形矩阵的迹交换公式。于是 (2) 证毕。

这个证明没有把 $L_i$ 当成四维格与一个重数格的张量积。只有取系数格 $U_i$ 时允许放大一次，余下的约束由实际的像 $B_i$ 给出。维数大于三时，第一节 B 中的 z 可能满四秩，步骤 (4) 就没有从核向量 k 开始的保证。
