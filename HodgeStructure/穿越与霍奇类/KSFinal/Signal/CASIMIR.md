# 任一共同非二式生成的四式都能恢复目标的直接推导

本页先给数学推导。它取消了半旋量分解、三重性以及复数域上的最高权计算。采用和 [ONE-QUERY](ONE-QUERY.md) 相同的符号，在实际模型中假定 $d>0$ 且标架族同时识别所有有理张量。$B$ 指共同二式楔乘的有理张成，$\mathcal F$ 指共同端同态的左右乘、迹乘单位和 $\chi$ 伴随生成的算子代数。

设 $p$ 为给定共同不变的有理交替四式。结论为
$$
                 D L_p D\in\mathcal F\iff p\in B.
$$
结合一次调用定理，任意一份这样的 $p\notin B$ 就可以在给定背景中单次精确恢复八轴投影。无需给商空间预先指定维数。命题不说明何处存在一份由代数循环给出的 $p\notin B$。

## 两个扇区和正定型

按前层四槽核 $K$，矩阵空间上的算子 $M$ 与全部四槽张量一一对应。$K(L_p)=p$，记 $S=\operatorname{Alt}K$，$\operatorname{Alt}$ 为带 $1/24$ 的完全交替。定义
$$
 \mathcal J=\{M: K(M)\text{ 交替},\ M\text{ 与未标记各二轴生成元的交换子作用交换},
                \ DMD\in\mathcal F\},
 \qquad
 \mathcal J_0=\{M\in\mathcal F:K(M)\text{ 交替}\}.
$$
$\mathcal J_0\subseteq\mathcal J$。只要对 $\mathcal J$ 构造到 $\mathcal J_0$ 的有理线性单射，即得到两者相等。这里两个空间都是有限维。

令 $a_i=E_i^{\mathsf T}$。用 $a_i$ 作用于一槽的所有线性变换，两两交换或反交换，平方为 $\nu_i I$。从任意有理正定型出发，逐次以
$$
 (g(x,y)+|\nu_i|^{-1} g(a_i x,a_i y))/2
$$
替代原型，使该槽变换成为比例 $|\nu_i|$ 的相似变换，且保留此前各个性质。对四槽置换平均，得到置换不变的有理正定型 $g$。完全交替是正交投影。算子 $M$ 后复合共轭 $\tau_i$ 时，$K(M\tau_i)$ 等于将后两槽同时乘 $a_i$ 再除以 $\nu_i$。对应的前两槽公式作用于 $K(\tau_i M)$。故它保持 $g$。以下把 $g$ 拉回到整个算子空间。对 $K(M)$ 交替的 $M$ 有
$$
       \langle M,N\rangle = g(K(M),S(N)).
$$

## 两槽作用的固定平均值

定义矩阵空间上的算子
$$
             C=\left(\sum_{i\ne j}\tau_i\right)^2.
$$
对 $M\in\mathcal J$ 及两个不同的未标记指标 $i,k$，记 $A=a_i a_k$，$\delta=-\nu_i\nu_k$。有 $A^2=\delta I$，$A$ 的全四槽导子杀死 $p=K(M)$，而
$$
 K(\tau_i\tau_k M)=(\nu_i\nu_k)^{-1} A_1 A_2 p .
$$
下标表示作用槽。因为 $M$ 与成对共轭交换，左复合与右复合的核相同。全交替后，$A_1A_2 p,A_1A_3 p,A_1A_4 p$ 的像相同。用 $A_1$ 乘总导子方程，得 $3\operatorname{Alt}(A_1 A_2 p)=-\delta p$。八个对角项和五十六个非对角项合计
$$
 S(MC)=\left(8+\frac{56}3\right)p=\frac{80}3p,\qquad
 \langle M,MC\rangle=\frac{80}3\|M\|^2.
$$

## 从平均值扣除两个免费部分

令 $P_0$ 为投到 $H$ 的符号投影，即保留全部八个未标记符号相同的部分。等价地，对选定的未标记指标 $i_0$，它是 $(1+\tau_i\tau_{i_0})/2$ 关于全部未标记 $i$ 的乘积。每个 $M\in\mathcal J$ 与其交换，并将 $H$ 映入 $H$。

在 $Z$ 上用前页的迹对偶基，令 $P_Z(X)=\sum_i\operatorname{tr}(w_i X)b_i$。则
$$
             P_0(X)=P_Z(X)+\nu_j^{-1}hP_Z(hX).
$$
在每个符号空间上即可检验。$P_Z$ 固定 $Z$，其他符号空间由迹对共轭不变而消失。第二项保留 $hZ$。所以 $MP_0$ 是若干项 $X\mapsto\operatorname{tr}(uX)v$ 之和，$u,v\in H$，属于 $\mathcal F$。另一个免费部分是 $MD=DMD$。

令 $N=64P_0+20D$。$M\in\mathcal J$ 时 $MN\in\mathcal F$，所以 $S(MN)\in B$。因此
$$
                       M\longmapsto L_{S(MN)}
$$
是 $\mathcal J\to\mathcal J_0$ 的有理线性映射。

## 单射

若上式为零，$S(MN)=0$，故 $\langle M,MN\rangle=0$。另一方面，$r$ 个未标记负号所在的空间上，$C$ 取值 $(8-2r)^2$。全九轴负号总数为偶数，所以 $D$ 恰在 $r$ 为奇数时取一。于是有

| $r$ | $0,8$ | $1,7$ | $2,6$ | $3,5$ | $4$ |
|---|---:|---:|---:|---:|---:|
| $C$ | 64 | 36 | 16 | 4 | 0 |
| $N$ | 64 | 20 | 0 | 20 | 0 |
| $C-N$ | 0 | 16 | 16 | −16 | 0 |

这些符号空间对选定的正定型正交。因此
$$
 \frac{80}3\|M\|^2=\langle M,M(C-N)\rangle\le16\|M\|^2,
$$
只能 $M=0$。由有限维和原有包含得到 $\mathcal J=\mathcal J_0$。于是 $D L_p D$ 免费便推出 $L_p$ 免费，由 [四槽左逆](../Low/RETRACTION.md) 得 $p\in B$。反向由 $L(B)\subseteq\mathcal F$ 立即得到。

这一步的关键是让扣除项进入免费空间，并让余算子的最大值严格小于交替不变量上的固定平均值。只用到一条不等式，无需求全部不变量的基。
