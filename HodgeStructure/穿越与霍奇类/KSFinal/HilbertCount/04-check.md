# 从零点到三百二十点的整系数复算

在此目录运行 python exact.py。脚本只用 Python 标准库，读数保存到 [coefficients.csv](./coefficients.csv)。按 $n$ 分行，$H=P+Q$、$D=P-Q$，其中 $P,Q$ 分别为偶槽、奇槽霍奇维数。没有把 $Q$ 宣称为非代数类维数。

| $n$ | $P_n$ | $Q_n$ |
|---:|---:|---:|
| 230 | 79675893661315968360288472695647 | 0 |
| 231 | 97812360283714776832586246141329 | 1 |
| 232 | 120037360370279354129535217646438 | 4 |
| 233 | 147263764059903125890112879340972 | 15 |
| 320 | 2649926771997180180731782400962838340632 | 7483788022367380324 |

## 计算一

按[式 (3)](./01-signed.md)生成两个十阶形式幂级数矩阵 $A(q)$，常数项均为单位阵。逆级数 $C$ 满足 $C_0=I$，
$$
                       C_n=-\sum_{j=1}^n A_j C_{n-j}.
$$
行列式的对数导数乘 $q$ 就是 $\operatorname{tr}(q A' C)$。再加上 $B_\pm$ 的同一导数，系数分别为 $24\sigma(n)$ 与 $22\sigma(n)+2\sigma(n/2)$，其中 $\sigma$ 是正约数和，非整数处取零。若总对数导数乘 $q$ 为 $\sum u_j q^j$，所求系数满足 $nf_n=\sum_{j=1}^n u_j f_{n-j}$。每次都做整除检查。另检验 $P,Q$ 皆为非负整数，$D$ 严格正以及 $Q$ 首个非零项。

## 计算二

用经典 Cauchy 分解及正交分支规则，偶槽维数按 $2\lambda$ 型 Schur 函数求和，奇槽按 $2\lambda+(1^{21})$ 型求和。这里 $\lambda$ 至多二十一行。对每一分拆 $\nu$ 用主特化
$$
         s_\nu(q,q^2,\ldots)
         =q^{\sum i\nu_i}\prod_{b\in\nu}(1-q^{\mathrm{hook}(b)})^{-1}
$$
并乘 $F(q)^3$。该项计算独立于积分矩阵的系数递推，复核偶槽零至三十五点以及奇槽零至二百六十六点。

## 计算三

偶槽全用普通正交配对，三个 Tate 字母每个正次数各有一枚。权重 $k$ 的 Gram 坐标有 $\lfloor k/2\rfloor$ 个，对应 $i+j=k,\ 1\le i\le j$。根据正交群第二基本定理，关系由二十二阶子式生成，第一次可能出现的总权重是 $2(1+\cdots+22)=506$。因此本表中的全部偶槽系数均应由
$$
                 \prod_{k\ge1}(1-q^k)^{-3-\lfloor k/2\rfloor}
$$
给出。脚本逐项独立核验。关于正交群与辛群的经典不变量描述可参阅 [Graphical methods and rings of invariants on the symmetric algebra](https://www.cambridge.org/core/journals/canadian-journal-of-mathematics/article/graphical-methods-and-rings-of-invariants-on-the-symmetric-algebra/AAEB893C004F282743344F5D98FC49EE)。

第 231 点的奇槽维数为一，与[首层计数](../Anchor/06-codimension.md)吻合。该点全部普通有理霍奇类是否代数，依然取决于唯一的行列式方向。
