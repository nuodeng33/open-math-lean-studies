# 把一次增益的全部方向放在同一张二次型内

[109](./109-occupied.md) 的卷积线可以在一个高维空间任意选择。这里允许输入的混合行也不在标准标记里对角。结果给出一条只读每秩去中心二陈的充分条件，和所有这样做仍不能改进的对象必须满足的半正定矩阵不等式。

## 一　假设与定义

用 [109](./109-occupied.md) 的 $N=512$ 及真实中心 h。稳定零首类超全纯丛 $F$ 的去中心整表在 $U_8$ 上同步。写 $V=U_8^\perp$，维数十四，曲面二次交型在负方向取负半为欧氏内积。$P(z)$ 是完整标准 Clifford 表在匹配度量下的反对称算子，$\|P(z)\|^2=N$ 对单位坐标成立。以 $W,\tau,T$ 表纯环面四式、曲面点费用及混合映射。$\xi_0=h$，负方向的单位标架记作 $\xi_i$，在公式中 $i<0$ 仅用来指遍历这十九枚负轴。按每个二式的欧氏内积定义线性泛函
$$
            L_i(B)=-\frac1N\langle P(\xi_i),B\rangle .
$$
令
$$
 m=L_0(T(h))>0,\quad
 r=\frac1m\sum_{i<0} L_i(T(\xi_i)),\quad
 R(u)=-\frac{\langle P(u),T(u)\rangle}{mN}\quad (u\in V).
$$
$R$ 是实际投影的二次型。下文不要求它可逆或半正定。

取实空间 $\mathcal D$ 为所有与三正算子交换、与原五负算子反交换的反对称矩阵。每个这样的 $D$ 都是八面旋群保持的二式。令
$$
 \begin{aligned}
 H_D(B)&=\tfrac12\Lambda_D^2(BW)
                -(\Lambda_D B)(\Lambda_D W)-\tfrac12B\Lambda_D^2 W,\\
 A(D)&=\frac1m\left(
          \sum_{i<0}L_i(H_D(T(\xi_i)))
                   -r L_0(H_D(T(h)))\right),\\
 J_D&=\sum_j\epsilon_j T(\xi_j) D T(\xi_j),\qquad
 B(D,u)=-\frac{\langle P(u),J_D\rangle}{mN}.
 \end{aligned}
$$
$J_D$ 对全二十二方向求和，$\epsilon_j$ 在正向为一、负向为负一。$J_D$ 的相乘是矩阵乘法，$H_D$ 里的相乘为外乘。

**定理。** 若存在 $D\in\mathcal D,u\in V$ 使
$$
              A(D)+B(D,u)-2\tau R(u)>0,                            \tag{1}
$$
则在原中心有另一份普通稳定零首类超全纯丛，原五枚负轴的同步性保留，负向归一总迹严格超过 $r$。

## 二　为什么每个严格证人都可实际实现

只需讨论 $u$ 单位的情形，因 (1) 对 D 和 u 共同齐次，$u=0$ 的严格情形可由任意充分小的非零 u 代替。按 [SpinGain 77](../SpinGain/77-reflections-at-fixed-polarization.md) 可在 $V$ 中稠密选取实际可反射的整根方向。$\mathcal D$ 由有理线性等式给出，因所用标记及匹配内积都可取为有理。它包含每一枚 $P(u)$，故其中可逆矩阵稠密。于是由连续性，可同时取使 (1) 成立的有理可逆 D 及已选方向。

作 [109](./109-occupied.md) 的平衡幂及一次卷积。实际卷积线用 $-D^{-1}$ 对应的二式的充分整倍。它仍与三正交换、与五负反交换，故是原八面同步不变的非退化线型。把它实正交化为独立的二字母块。在某块上 $D=\alpha e_1e_2$，则 $-D^{-1}$ 对应 $\alpha^{-1}e_1e_2$，取积分字顶次后除该块的秩倍，作用为 $1+t\alpha\Lambda_{e_1e_2}$。逐块相乘即得 $\exp(t\Lambda_D)$。几何上的中次集中按 [SpinGain 79](../SpinGain/79-crossed-Fourier.md) 只用非退化和固定输入，故同样可用。

[109 第二节](./109-occupied.md) 的计算对一般 B 保持原样，$T_k(t)$ 在除以 k 后的二阶主项为 $kH_D(T)$。设曲面向量值的混合类为
$$
                \mathcal B=\tfrac12\sum_j\epsilon_j\xi_jT(\xi_j).
$$
逐项使用外乘恒等式
$$
  \Lambda_D(B^2)-2(\Lambda_D B)B=2BDB
$$
右边为矩阵积，即得 $[\Lambda_D(\mathcal B^2)-2(\Lambda_D\mathcal B)\mathcal B]_{p_X}=J_D$。所以曲面点行导数首项为 $k^2 J_D/2$。这些结论不需要 B 与 D 交换或反交换。定值样例的逐字母检查见 [112](./112-matrix.py)。

取共同尺度 $L t\to1$。真实剩余曲面线为 $Lu$，沿回程后在输入端再作实际反射 $R_u$。在适配 u 的正交基上，额外的点行项只改变 u 这一列，因此它对规范化总迹贡献恰由 $B(D,u)$ 给出。若 $R(u)\ge0$，按 [109 第四节](./109-occupied.md) 的点费上界可得
$$
      \liminf_k\liminf_L \frac{L^2}k
                  \big(r_{\rm new}(k,L)-r\big)
           \ \ge\ A(D)+B(D,u)-2\tau R(u).
$$
若 $R(u)<0$，直接在曲面端作反射即可将原迹增加 $-2R(u)$，不必卷积。于是每个严格证人均可由有限操作实现。

## 三　矩阵判据与对角情形的简化

若没有这样的改进，上式必须恒不为正。把 $B(D,u)=\langle \mathscr B D,u\rangle$，仍以 $A,R$ 表其自伴矩阵，则必须有
$$
 \boxed{\qquad
       \begin{pmatrix}
         -A &-\mathscr B^*/2\\
          -\mathscr B/2&2\tau R
       \end{pmatrix}\succeq0 .\qquad}                                \tag{2}
$$
特别地，$\ker A\subseteq\ker\mathscr B$，$\ker R\subseteq\ker\mathscr B^*$。在 $\tau>0,\ R>0$ 时，等价于
$$
        -A(D)\ge\frac1{8\tau}
                \langle R^{-1}\mathscr B D,\mathscr B D\rangle .
$$
这不是原问题的充分必要条件，只是本增益法给出的必要条件。

若 $T(\xi_j)=-mr_jP_j$，$P_j=P(\xi_j)$，三个正向和原五负向的 $r_j=1$，其余 $r_j$ 严格正。取适配 $V$ 的标架。记 $J_j=3+\sum_{i<0}r_i^2-2r_j^2$。由于 $P_jP_iP_j$ 对每对轴只为 $\pm P_i$，循环移动矩阵迹得
$$
             (\mathscr B D)_j=mJ_j\frac{\langle P_j,D\rangle}{N},
                        \qquad \xi_j\in V .
$$
按 [109](./109-occupied.md) 的交换子计算，$H_D(P)=D_{PD}\Lambda_D W+\Lambda_{DPD}W$。在取投影时第一项给每个坐标相同的相对贡献 $-2\langle D,\Lambda_D W\rangle/N$，归一后抵消。因此
$$
 \boxed{\ \
 A(D)=\frac1N\sum_{i<0}r_i
    \left\langle W,\,
             P_i\wedge(DP_iD)-P_0\wedge(DP_0D)\right\rangle .
 \ }                                                               \tag{3}
$$
在原五轴同步且其余 $0<r_i\le1$ 时 $J_j\ge7$，故 $-A$ 至少须具有十四个独立的正方向。若放宽到允许某一 $r_j=0$ 且其它仍非负，则 (2) 的右下块在该轴上为零，非对角块却不为零，直接给出改进。因而空方向只是这个联合判据的一种情形。

只看 $D=P_j$ 能回到 [109](./109-occupied.md)。更强的是可以加任何与全部 $P_j$ 正交、但仍属于 $\mathcal D$ 的 $\Delta$。这不改 $\mathscr B D$，却能改变 (3) 的值。因此单独核对标准的十四个方向不能代替整个矩阵判据。

## 四　有理核验的范围

输入有理时可在有理坐标上写 (2)。$U_8$ 对应的交换和反交换矩阵条件可直接作有理线性消元。各个单位坐标未必有理时，方向求和改用交型的有理逆矩阵。判断严格失败只需一个负值向量，即可用第三节的真实存在性推论。反过来，(2) 成立仍不排除高阶、有限角度和改换几何输入等其它提高办法。
