# 在恰好两条链上，长度二的最短步长不是统一下界

沿[双链构造](./two-polynomial.md)和[统一步长](./chain-budget.md)。取 $a=m+1,\ m\ge4$。考虑特定的测量
$$
 A=L^d,\quad A^a=0,\qquad
                  c=\operatorname{tr}(A'(0)L(0))\ne0
$$
在 $\mathbb C[\tau]/\tau^m$ 的有限自由模上实现。$W=L(0)$ **恰有两条** Jordan 链，要求 $A(0)$ 为纯长 $2$，也可改为纯长 $a-2$。不预设形变齐次或可赋权。

**工作定理。** 以上两种情形的最小步长都恰为
$$
                               d_{\min}=2m-3.
$$
上界改用双链稿第一节 $k=2$ 的 $P,Q$，取 $d=2m-3$，位移 $w_2=m-1$，$w_1=0$。右上角最小指数至少 $w_2-(m-1)=0$，左下角至少 $d-w_2-(m-2)=0$。其余条件均保持。以下证明所有两链输入的下界。

## 1　两条链变成两张表

设 $k=2$ 或 $a-2$，则两条链都长 $dk$。任选链首提升，作用 $L$ 的前 $dk$ 次幂，所得向量在整个厚层为一组基。写 $L^{dk}$ 作用于两枚链首的关系为两列，构成表
$$
          F=z^{dk}I+\tau F_1(z)+\cdots+\tau^{m-1}F_{m-1}(z),
                     \qquad\deg_z F_i<dk .
$$

以 $z$ 作用为 $L$，两列生成全部关系，因为首一降幂以后余项落在所给基的范围内。故 $FG=z^{ad} I$ 有多项式解。由首一降幂，$G$ 的形状与 $F$ 相同，但 $k$ 改为 $a-k$。在 $z$ 可逆处两表均可逆，故 $GF$ 同样给 $z^{ad}I$。换基可能改变 $L_1$ 一枚与 $W$ 的交换子，与 $W^d$ 配对为零。按双链稿第二节的链末公式，
$$
          c=-d[z^{dk-d-1}]\operatorname{tr}F_1(z).
$$
除去各自首项，$F/z^{dk}$ 与 $G/z^{d(a-k)}$ 的一次项互为相反。故必要时交换两表后，一律可写
$$
 \begin{gathered}
 P=I+\sum_{i=1}^{m-1}\tau^i P_i,\quad Q=I+\sum_{i=1}^{m-1}\tau^i Q_i,
          \qquad PQ=QP=I\bmod\tau^m,\\
 \deg_{z^{-1}}P_i\le 2d,\qquad
 \deg_{z^{-1}}Q_i\le(m-1)d,\qquad
          [z^{-d-1}]\operatorname{tr}P_1\ne0 .
 \end{gathered}                                                     \tag{1}
$$
两张表均用 $z^{-1}$ 的多项式，暂时把它们视为普通 $\tau$ 多项式，乘积只在注明处截断。

## 2　在最高斜率处同时调一组基

对未截断的 $f=\det P$ 取
$$
          \lambda=\max_{i\ge1}
                      \deg_{z^{-1}}([\tau^i]f)/i .
$$
只看非零项，由 (1) 有 $\lambda\ge d+1$。令 $\tau=z^\lambda x$，允许统一分母次的形式 Laurent 级数。记 $\nu(z)=1$，所有矩阵的赋值下界按条目计算。重新以 $P_i,Q_i$ 记代换后的 $x^i$ 系数。此时 $f$ 的所有系数整，模正赋值的 $f_0(x)$ 是非常数。并且
$$
        \nu(P_i)\ge i\lambda-2d,\qquad
        \nu(Q_i)\ge i\lambda-(m-1)d .                              \tag{2}
$$
所以 $P_i$ 只可能在 $i=1$ 有负赋值。若 $P_1$ 也整，则 $Q$ 由截断求逆同样整。取剩余得到 $\bar P,\bar Q$，次数各至多 $1,m-2$，故它们的截断逆已经是多项式逆，违背 $\det \bar P=f_0$ 非常数。

写 $\mu=-\nu(P_1)>0$，有 $\mu\le2d-\lambda<\lambda$。$\operatorname{tr}P_1=[x]f$ 为整，$\det P_1=[x^2]f-\operatorname{tr}P_2$ 也整。于是 $z^\mu P_1$ 在剩余域是非零平方零矩阵。取常向量 $v$ 使该剩余矩阵不杀它，以
$$
                 z^\mu(P_1-\operatorname{tr}(P_1) I)v,\quad v
$$
作整换基，其约化线性无关。

由二阶 Cayley–Hamilton 关系，现在
$$
                P_1=\begin{pmatrix}0&z^{-\mu}\\
                      -z^\mu\det(P_1)&\operatorname{tr}P_1\end{pmatrix}.
$$
整换基保持 (2)。$[x^3]f$ 由 $\operatorname{tr}P_3$ 及 $P_1,P_2$ 的混合行列式给出。唯一可能非整的项是 $-z^{-\mu}(P_2)_{21}$，故
$\nu((P_2)_{21})\ge\mu$。$i\ge3$ 时 $\nu(P_i)\ge3\lambda-2d>\mu$。

对两表同时左乘 $\operatorname{diag}(z^\mu,1)$ 并右乘其逆。所有 $P_i$ 现均整，故截断逆 $Q$ 也整。取剩余，仍记 $\bar P,\bar Q$。由以上界
$$
        \deg\bar P\le\begin{pmatrix}1&1\\2&1\end{pmatrix},
       \qquad
        \deg\bar Q\le\begin{pmatrix}m-2&m-2\\m-1&m-2\end{pmatrix}.
$$
更精确地，$\bar Q_{12}$ 的第 $i$ 项能非零需 $i\lambda+\mu\le(m-1)d$，而 $\bar Q_{21}$ 需 $i\lambda-\mu\le(m-1)d$。这里 $Q_i$ 的初始界只经过前述整换基和这一次对角缩放。

## 3　两枚极限次数必须同时用尽

上述次数相乘给出精确形状
$$
              \bar P\bar Q=I+x^m C,\qquad
              \bar Q\bar P=I+x^m C'
$$
其中 $C,C'$ 是常数下三角阵。两表常数都是 $I$，比较 $(\bar P\bar Q)\bar P=\bar P(\bar Q\bar P)$ 的第 $m$ 项得 $C=C'$。令 $p_{ij},q_{ij}$ 分别表示单个位置的多项式，则
$$
     C_{11}=[x^m]p_{12}q_{21}=C'_{11}
                           =[x^m]q_{12}p_{21}=C_{22} .
$$
这两个对角项不能同时为零。不然 $\det(\bar P\bar Q)=1$ 反迫 $\det\bar P$ 为常数。因此 $q_{12},q_{21}$ 必须分别达到次数 $m-2,m-1$。用上一节的精确界相加得
$$
           (2m-3)(d+1)\le (2m-3)\lambda \le 2(m-1)d .
$$
即 $d\ge2m-3$，证毕。

特别对 $m\ge5$，这里即使允许任意变系数的两条耦合链，最小步长也已比[不计链数时的统一下界](./chain-budget.md)多出 $m-3$。后一个下界是否在增加链数后总可达到，需要另外论证。
