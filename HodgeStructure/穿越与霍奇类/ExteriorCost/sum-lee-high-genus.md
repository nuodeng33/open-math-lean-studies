# 不限属数的椭圆双盖，任意重数及正负号的简单卷积

本组把 [350](./sum-lee-mixed-powers.md) 的偶数槽方法推至任意属数，并保留指定余维及任意独立辅助簇。仍取固定复椭圆 $E$，有限多张连通有分歧双盖 $f_i:C_i\to E$，但每份允许任意正偶数 $s_i$ 个分歧点。给 $f_i$ 作一份平移，使分歧值 $x_{i,1},\ldots,x_{i,s_i}$ 的和为零。要求
$$
      \bigoplus_i \operatorname{End}(E)^{s_i}/
                              \operatorname{End}(E)\mathbf1
            \ \longrightarrow\ E(\mathbf C)/E(\mathbf C)_{\rm tors},
               \qquad (a_{i,j})\longmapsto\sum a_{i,j}x_{i,j}
\tag{1}
$$
单射。这里左端按每个 $i$ 各扣一枚全一向量。平移的不同选择只差扭点，不影响 (1)。这允许很一般分歧表，因原点表在全部 $E^{s_i}$ 内移动时，除了每组的和关系，任一额外关系只切出可数个真代数子集。每张盖仍可在同一和内外任意重复。

## 一　每个最高权都能用真实同底对应读回

设 $P_i$ 还是反号中间延拓，$V_i=H^0(E,P_i)$。由 (1)，每个有序差都非扭且在同组及各异组标记内唯一，所以 [314](./sum-lee-pencils.md) 给满特殊线性群的直积。又各自的顶外幂在卷积上是零点 Tate，由 [306](./sum-jacobian-retract.md) 及新中心坐标即得。因此联合卷积群恰为
$$
                            H=\prod_i\mathrm{SL}(V_i).
$$
$\dim V_i=s_i$。反号为实的，故对每张曲线改底映射为 $-f_i$ 就给卷积对偶。

对任何总槽数 $m$ 的有符号和 $f:X\to E$，全反号投影 $e$ 的 $eRf_*\mathbf Q[m]$ 仍半单反常。联合群的简单标记为
$$
           \boldsymbol\lambda=(\lambda_i)_i,\qquad
                  \lambda_i=(\lambda_{i,1}\ge\cdots\ge\lambda_{i,s_i}=0)
$$
即各个特殊线性群的整优势权。在给定的槽字中只取实际出现的标记。记相应简单反常层为 $Q_{\boldsymbol\lambda}$，全零的为点层，其余必满支撑。用 $S_{\lambda}$ 表 Schur 函子，置 $l=\sum_i|\lambda_i|$。则一个具体几何模型是 $|\lambda_i|$ 个 $P_i$ 的正向卷积取 Schur 投影，再取全体卷积，对应
$$
                      W_{\boldsymbol\lambda}
                        =\bigotimes_i S_{\lambda_i}(V_i).
$$

这里可以在有理数上取自转置的实际原始投影。对称群的 Specht 表示有有理模型且绝对不可约，故群代数在相应块上给整个有理矩阵代数。以群平均的有理正定内积取任一有理直线的正交投影，回到群代数为自伴随。取相同槽置换的实际图，并计入一次 Künneth 的符号，即得所求的幂等。各 $s_i$ 偶，所以 $-1$ 同时属于每个特殊线性群，故 $l\equiv m\bmod2$。

令 $\mathcal L_{\boldsymbol\lambda}$ 为非零标记的一般局部系统。它由上述正向和纤维的 $l-1$ 次上同调给出，有非退化交型。每个原有符号的张量字中，所有 $\boldsymbol\lambda$ 的出现都能用实际相对对应抽出，再用实际相对对应从此模型放回，Tate 位移为 $-(m-l)/2$。确实这就是把 $H$ 的相应交织放到两组槽的对偶张积中，再按 338、344 用零点支撑的实际循环回收。可以只用有理的标准对角、每个 $V_i$ 自转置顶幂的支撑向量与位置置换作这些运算。这里 $l$ 可能大于 $m$，没有将正向模型的长度当成最短长度。

## 二　极端权只出现一次

设
$$
       \Lambda=\bigoplus_i\mathbf Z^{s_i}/\mathbf Z\mathbf1,\qquad
       B_{\boldsymbol\lambda}=
           \left\{\sum a_{i,j}x_{i,j}:\
                  (a_{i,j})\in\Lambda
                   \text{ 是 }W_{\boldsymbol\lambda}\text{ 的权}\right\}.
$$
按 [330](./sum-lee-rays.md)，$V_i$ 的点权为标准坐标 $x_{i,j}$，单值权为 $-1$。由全一关系和 (1)，点权计算与标准对角环面完全一致，无额外合并。所以

* 全部跳点恰为 $B_{\boldsymbol\lambda}$，每点亏秩是相应权的重数，消失圈单值为 $(-1)^l$。
* 每个最高权的 Weyl 共轭位置，亏秩均恰为一。在其它位置允许重数。
* $l$ 偶时每一枚经线都是幺幂，$(T-1)^2=0$。极端位置给辛剪切。

因为满支撑中间延拓在该点的消失空间等于 $\operatorname{im}(T-1)$，而 330 中求得的其上单值已为标量。特别任一非零偶长标记的局部系统秩至少二。
