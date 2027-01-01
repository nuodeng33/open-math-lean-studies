# 任意内块用两条链时的准确步长

沿[双链构造](./two-polynomial.md)。固定 $m\ge4,\ a=m+1$ 和 $2\le b\le a-2$。在 $\mathbb C[\tau]/\tau^m$ 的有限自由模上取矩阵 $L$，令
$$
      W=L(0),\qquad A=L^d,\quad A^a=0,\qquad
                        c=\operatorname{tr}(A'(0)W)\ne0 .
$$
要求 $W$ 的 Jordan 链恰有两条，$A(0)$ 纯长 $b$。不允许额外满长块，但**不对 $L$ 施加任何分次、移位或稀疏限制**。

**工作定理。** 在上述模型内，步长的最小值为
$$
       \boxed{\quad
         d_{\min}=2\max(b,a-b)-1=m+|a-2b|.
        \quad}
$$
所以它比[任何链数的统一下界](./chain-budget.md)多出的量，精确等于块长与互补块长的差。这里给出[纯二块初证](./chain-two-sharp.md)的推广，两侧的主元一般都不能从一次项直接读出。

写 $k=\min(b,a-b),\ l=\max(b,a-b)$，故 $2\le k\le l,\ k+l=m+1$。上界取双链稿第一节 $P,Q$，含正中修正。将 $d$ 改为 $2l-1$ 且位移改为 $w_1=0,w_2=l$。右上角最低指数至少 $w_2-l=0$，左下角至少 $d-w_2-(l-1)=0$。又 $w_2<d+1$，所有关系仍严格首一，整层及一次迹的证明不变。以下证下界。

## 1　首项矩阵与两枚行列式的最高斜率

反设 $d<2l-1$。沿[纯二块第一节](./chain-two-sharp.md)的两列首一消元，$W$ 的两条链都长 $db$。用提升的链首列出关系矩阵和补矩阵，分别除以首项，必要时交换两表。于是得到
$$
 \begin{gathered}
 P=I+\sum_{i=1}^{m-1}\tau^i P_i,\quad Q=I+\sum_{i=1}^{m-1}\tau^i Q_i,
          \qquad PQ=QP=I\bmod\tau^m,\\
 \deg_{z^{-1}}P_i\le kd,\qquad
 \deg_{z^{-1}}Q_i\le ld,\qquad
          [z^{-d-1}]\operatorname{tr}P_1\ne0 .
 \end{gathered}                                                     \tag{1}
$$
此处 $z$ 在未归一的首一关系中代表 $L$。换基给 $L_1$ 加与 $W$ 的交换子，不影响 $c$。交换两表只给最后一项加负号。

取**未截断**的 $f=\det P,\ g=\det Q$，令
$$
       \lambda=\max_{i\ge1,\ u=f,g}
                  \frac{\deg_{z^{-1}} [\tau^i]u}{i}
$$
只对非零项取极大。因 $[\tau]f=\operatorname{tr} P_1$，有 $\lambda\ge d+1$。代入 $\tau=z^\lambda x$，统一分母后在 $D=\mathbb C[[z^{1/e}]]$ 的分式域里工作，$\nu(z)=1$，矩阵的赋值下界逐项理解。以同一记号表示代入后的表，$P_i,Q_i$ 改指 $x^i$ 的系数。

有 $\nu(P_i)\ge i\lambda-kd,\ \nu(Q_i)\ge i\lambda-ld$。$f,g$ 均整，剩余 $\bar f,\bar g$ 至少一个非常数，都在零点取一，且
$$
            \deg\bar f\le2k-1,\qquad \deg\bar g\le2l-2 .
$$
第一界因 $2k\lambda>2kd$；第二界因 $(2l-1)\lambda>2ld$，后者恰用反设。故 $\bar f\bar g$ 非常数，次数小于 $2m$。

## 2　从乘积余项中找出同一枚主元

写
$$
     PQ=I+x^m R,\qquad QP=I+x^m S,\qquad R(0)=S(0)=C .
$$
末一等式由 $RP=PS$ 且 $P(0)=I$。记 $\delta=ad-m\lambda\le d-m$。对 $i\ge0$ 有
$$
    \nu([x^i]R),\ \nu([x^i]S)\ \ge\ i\lambda-\delta .
$$
若 $\delta<0$，则 $\bar f\bar g=1$，矛盾。又 $2\delta<\lambda$，因 $d<2l-1\le2m-3$。在行列式中，含任何 $R$ 正次项的乘积都至少有 $\lambda-2\delta>0$ 的赋值。因此
$$
         fg=1+x^m\operatorname{tr} C+x^{2m}\det C
                                   +\text{各系数赋值皆正的余项}.
$$
于是 $\operatorname{tr}C$ 是单位，$\det C$ 赋值为正，纵然 $C$ 的个别条目未必整。这里用足了上一节的非常数和严格次数界。

同时改两份表的常数基，使 $C$ 整。若已整，无须动作并记 $\mu=0$。否则取 $\mu=-\nu(C)\le\delta$。$z^\mu C$ 的剩余为非零平方零阵。取常向量 $v$ 使该阵不杀它。先以
$$
                z^\mu(C-\operatorname{tr}(C) I)v,\quad v
$$
作整换基，两列模极大理想线性无关。在此基中 $C$ 的两行是 $(0,z^{-\mu})$ 和 $(-z^\mu\det C,\operatorname{tr}C)$。再对两张表同时左乘 $\operatorname{diag}(z^\mu,1)$、右乘其逆，恰使 $C$ 整。这些变换只依赖 $z$，不依赖 $x$。任何条目的赋值下界至多损失 $\mu$。故 $R,S$ 均整，正次项赋值仍为正，约化都是同一常数矩阵 $C_0$，其两根为 $0,\overline{\operatorname{tr}C}\ne0$。

## 3　为什么因子本身也整

这一点不能从乘积整直接推出。记 $u=z^{1/e}$，在环 $\mathcal R=\mathbb C[x][[u]]$ 内考虑 $R,S$。两者有相同的特征多项式，因为 $P$ 在分式域上可逆，且 $RP=PS$。按 $u$ 逐阶提升两枚不同的常数根，得 $\alpha_1,\alpha_2\in\mathcal R$；每次只用除以非零常数导数。取 $C_0$ 的一组特征基，再分别用
$$
         \frac{R-\alpha_j I}{\alpha_i-\alpha_j},\quad
         \frac{S-\alpha_j I}{\alpha_i-\alpha_j}\quad(i\ne j)
$$
投向对应的特征列。

所得两份基矩阵 $U,V$ 在 $\mathcal R$ 内可逆，模 $u$ 恰是同一常数基。因为 $RP=PS,\ SQ=QR$，且 $\alpha_1-\alpha_2$ 可逆，
$$
          U^{-1}PV=\operatorname{diag}(p_i),\qquad
          V^{-1}QU=\operatorname{diag}(q_i)
$$
是 $\mathcal R[1/u]$ 中的对角阵。各对满足
$$
                 p_i q_i=1+x^m\alpha_i .
$$
这里赋值在 $\mathcal R[1/u]$ 上按首个非零 $u$ 次数取，乘法可加，因为 $\mathbb C[x]$ 是整环。右边赋值为零。又 $P(0)=Q(0)=I$，两组基约化相同，故 $p_i(0),q_i(0)$ 在 $D$ 中都是单位。每个 $p_i,q_i$ 自己的赋值于是都不大于零，相加为零迫使二者均为零。乘回基矩阵后 $P,Q$ 均整。特别在**第二节末的常数换基**中它们原本就能逐项约化；后面带 $x$ 的换基只用于证整性。

## 4　下三角矩阵导致矛盾

在第二节末的基中，$P_i$ 的对角及右上角仍有下界 $i\lambda-kd$，左下角至少有 $i\lambda-kd-\mu$。因 $\mu\le\delta<\lambda$，
$$
       \deg\bar P\le\begin{pmatrix}k-1&k-1\\k&k-1\end{pmatrix},
       \qquad
       \deg\bar Q\le\begin{pmatrix}l-1&l-1\\l&l-1\end{pmatrix}.
$$
两式对 $\mu=0$ 也适用。

于是 $\bar P\bar Q=\bar Q\bar P=I+x^m C_0$ 的右上角为零，因为 $k+l-2=m-1$。两个乘法顺序还给出
$$
       (C_0)_{11}
        =[x^m]\bar P_{12}\bar Q_{21}
        =[x^m]\bar Q_{21}\bar P_{12}
        =(C_0)_{22}.
$$
$C_0$ 是对角相同的下三角阵，不能有两枚不同特征值，与第二节矛盾。故 $d\ge2l-1$。

这个论证的关键是若步长更小，两枚行列式只能剩下一个非平凡的主特征值。分开两份秩一作用后便可取整，而取整后的次数又不许两条链具有不同的主特征值。现有上界与排除均针对 $A=L^d$ 的两链测量；未推出一般霍奇方向的最小几何秩。
