# 180　带坐标的迹精确读取支撑权二十一

对[171 第一节](./171-table.md)的每个当阶矩泛函，都有
$$
             T_n(\psi^2\alpha;f)=2^{21}T_n(\alpha;f)
                \qquad(\alpha\in K_0^W(X_n)) .                     \tag{1}
$$
这里 f 为任一坐标单项式，$\psi^2$ 为 Adams 操作。特别地，广义权异于二十一的有理元素的所有矩都为零。**并未断言**二十一权上的矩无核。

## 一　局部化到光滑投影的一点

把投影底换到[173](./173-idempotents.md)中的局部 Artin 环 $A=Q_n$。矩的值用这里的迹检验就足够，因为投影底原来的多项式环模 $t^{n+1}$ 注入 A。中央支撑只剩有限多点，各点剩余域等于 k。投影在这些点的环境上光滑，见[178](./178-price.md)第二节。相对维数记作 c，这里为二十一。

每个点沿极大理想完备化，环境成为 $E=A[[u_1,\ldots,u_c]]$。支撑在该点的有限长度模不因完备化而改变。有限长度且投射维数不超过 c 的模对 A 自由，证法同[170 第二节](../SpinSupport/170-amplitude.md)。反向也成立，见下节的 Koszul 消解。在局部模型，参数 u 给出正则列，其闭子概形的底层就是该点，所以仍可用第 170 份引用的 K 群比较。原矩等于这些点上的局部迹之和。换底及完备化与 Adams 操作相容，故逐点证明即可。

## 二　平方的两组 Koszul 变量

取有限自由 A 模 V，给定 c 个两两交换、联合幂零的矩阵 $M_i$，使 $u_i$ 作用为 $M_i$。在 $E\otimes_A V$ 上按 $u_i-M_i$ 作 Koszul 复形即得到 V 的有限自由 E 消解。确实逐个消去 $u_i$ 时，取值于幂零矩阵 $M_i$ 有定义，除以 $u_i-M_i$ 的余数恰好给这个取值，且该算子单射。也可先对多项式环作同一计算再完备化。

在含有理数的环上，$\psi^2[V]$ 等于导出张量平方的带次数交换作用的正特征项减负特征项。可用 [Brown、Miller、Thompson、Walker 定理 6.12 与推论 6.14](https://arxiv.org/pdf/1601.05072#page=22) 的支撑版本。按上段消解计算导出张量平方。在 $E\otimes_A V\otimes_A V$ 上两组 Koszul 算子原为
$$
             u_i-M_i\otimes1,\qquad u_i-1\otimes M_i .
$$
改取和的一半及差，得到
$$
        u_i-U_i,\quad L_i,\qquad
        U_i=\tfrac12(M_i\otimes1+1\otimes M_i),\quad
        L_i=M_i\otimes1-1\otimes M_i .
$$
带次数交换作用在两份 V 上为换位 $\sigma$，在第一组外代数生成元上是恒等，在第二组上则逐个乘负一。

先取第一组同调，等变地消去全部 $u_i-U_i$。剩下的是 $V\otimes_A V$ 上按 $L_i$ 作的 Koszul 复形，E 通过 $u_i\mapsto U_i$ 作用。其第 j 项是 $\binom cj$ 份 $V\otimes_A V$，带交换作用 $(-1)^j\sigma$。每项与它的两个特征直和项均对 A 自由且支撑在所选点，故都能在上述迹范畴里计算。

## 三　两个符号相消

复形的第 j 项按 K 群取交替号，恰与交换作用中的 $(-1)^j$ 抵消。对局部函数 f 得
$$
     T_n(\psi^2[V];f)=
           \sum_{j=0}^c\binom cj\operatorname{tr}
                          \big(\sigma\, f(U)\mid V\otimes_A V\big).
$$
这里投影到两特征项后取迹差就是插入交换作用。直接按基取迹有
$$
             \operatorname{tr}\big(\sigma(P\otimes Q)\big)
                         =\operatorname{tr}(PQ).
$$
对任一单项式展开 $U_i$ 的幂，全部 $M_i$ 互相交换，每一项合并两边的因子后都给同一个 $M^\nu$，总系数为一。幂零性让形式幂级数 f 也只需有限项。故上式等于 $2^c\operatorname{tr}(f(M)\mid V)$。按点相加即得 (1)。
