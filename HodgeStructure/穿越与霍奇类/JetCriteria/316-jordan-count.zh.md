# 316　对称三槽的临界次数与两个额外顶点

沿 [314](./314-cubic-jordan.zh.md)、[315](./315-bracket-count.zh.md)。取 $P=B$，$r=2q\ge6$，$N_B=q(2q-1)-1$。记 $\langle X,Y\rangle=\operatorname{tr}_M(XY)$，$L_XY=XY+YX-\frac2r\langle X,Y\rangle1$。由 311，全部可用三槽只有
$$
                  g(X,Y,Z)=\langle L_XY,Z\rangle
$$
的一维张成，因三阶迹在辛自伴位置上完全对称。

**手证结论。**
$$
            \boxed{\ \nu(B)=N_B+
                      \begin{cases}2&r=4^h,\ h\ge2,\\0&\text{其余}.\end{cases}\ }
$$
本份先证下界和通常上界，再给出只需另两次输入的具体运算。下一份证明这两次确实足以恢复体积。

## 一　等号的唯一图型

仍先展开到某个有非零最高交替的纯连接图，并把所有二槽吸收为边。任一顶点若有两个外位置，就因 $g$ 的对称性被交替杀掉。故至少有 $N_B$ 个三价顶点。若取等号，每个顶点恰有一枚外位置，余下内图的各顶点均为二价，故完全由若干分离的圈组成，允许长一及长二。每个长度 $j$ 的圈给 $\operatorname{Tr}_B(L_{X_1}\cdots L_{X_j})$，先交替后按 314 式 (2) 给
$$
                         (r-2^{(j-1)/2})\,t_j
$$
对奇数 $j\ge3$ 成立。偶长按循环号为零，长一因没有一次不变量也为零。

由 312 的清单，分离的各圈只有把 $5,9,\ldots,4q-3$ 各用一次才有可能取得非零体积。若 $r$ 不是四的幂，则这些圈全部有效，恰达 $N_B$。若 $r=4^h\ge16$，长度 $j_*=4h+1$ 确在清单中，且这一圈全消。此时 $N_B$ 个顶点不够。由 $3t-N_B$ 必偶，至少还需两枚。

## 二　一项只在证明中使用辛李代数的恒等式

在 $B$ 上给两枚输入 $X,Y$ 定义交替矩阵
$$
          (X\wedge Y)(Z)=X\langle Y,Z\rangle-Y\langle X,Z\rangle .
$$
它们张满 $\mathfrak{so}(B)$。取 $B$ 的任一对偶基 $e_i,e^i$。在 $\operatorname{End}(B)$ 上置
$$
                    \mathcal C(T)=\sum_i L_{e_i}T L_{e^i}.
$$
这里新增的两个三价顶点彼此由一枚逆交型相接，各自另有两条内边。由三线性式的对称性
$$
\begin{aligned}
  \mathcal C(X\wedge Y)
      &= [L_X,L_Y]\\
      &=\rho([X,Y])-\tfrac4r(X\wedge Y),\qquad
        \rho(H)(Z)=[H,Z]\quad(H\in\mathfrak{sp}(M)).
\end{aligned}
$$
第一步用 $\sum_i L_{e_i}X\,\langle Y,L_{e^i}Z\rangle=L_XL_YZ$，第二步直接展开，两枚三阶迹相减为零。

对 $H\in\mathfrak{sp}(M)$，
$$
   \operatorname{Tr}_B((X\wedge Y)\rho(H))
             =2\operatorname{tr}_M(H[X,Y]).
$$
事实上左端等于 $\langle Y,[H,X]\rangle-\langle X,[H,Y]\rangle$。令 $H_\mu,H^\mu$ 为 $\operatorname{tr}_M$ 在 $\mathfrak{sp}(M)$ 上的一组对偶基。因 $X\wedge Y$ 张满，对任意斜算子 $T\in\mathfrak{so}(B)$ 及 $S\in\operatorname{End}(B)$，
$$
 \operatorname{Tr}_B\!\left((\mathcal C(T)+\tfrac4r T)S\right)
   =\tfrac12\sum_\mu
      \operatorname{Tr}_B(T\rho(H_\mu))
      \operatorname{Tr}_B(S\rho(H^\mu)).                            \tag{1}
$$

这个等式的方向很重要。实际运算只用左边，即 $B$ 上的交型与 $g$。右边的 $M$ 及辛李代数对偶基只用于计算输出，并未把额外辅助空间上的张量作为可免费输入的资源。
