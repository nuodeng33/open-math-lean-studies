# 第 42 页两槽消元的直接恒等式

下述两行可以替换第 42 页第 2 节对 $C_m$ 最高空间及两个提升系数的核查。它们只使用前三个坐标。特别是 $m$ 或 $V$ 的维数增加时不需要重新猜测系数。

## 1　直接求出所需最高向量

令 $D=f_1,E=f_2$ 为将行索引 $1\to2$ 与 $2\to3$ 的两个导子，一切乘积从右向左作用。沿第 42 页 $T=\det(w,x,y), B=[wx]y_1,C=[wy]x_1, L=[xy]$。令
$$
 u_{a,n}=T^a(C^n-B^n)/L .
$$
它为多项式，因为 $C-B=w_1 L$。若 $a+n=m$，则它属于第 42 页的 $C_{m-1}$，被 $(x\cdot\partial_w)(y\cdot\partial_w)$ 消去。导子 $D,E$ 都与这两次收缩交换。令 $Z_{ij}=x_i y_j+x_j y_i$。定义
$$
\begin{split}
 \mathcal P_n(F)&=n Z_{12}F-2x_1 y_1 D F ,\\
 \mathcal Q_n(F)&=2(n+1)^2 n Z_{23}F
                  -2(n+1)n Z_{13} D F-4(n+1)^2 x_2y_2 E F\\
       &\quad+ Z_{12}\big((n+1)(n+2)DE F-n^2ED F\big)\\
       &\quad+x_1y_1\big(-2(n+1)D^2E F+2n DED F\big).
\end{split}
$$
两行都落入第 42 页的 $R_2 C_{m-1}$。对 $a\ge0,n\ge1,m=a+n+1$，
$$
\begin{aligned}
 \mathcal P_n(u_{a+1,n})
       &=n T^{a+1}(C^n+B^n),\\
 \mathcal Q_n(u_{a,n+1})
       &=(n+1)^2(n+2) T^{a+1}(B^n-C^n).
\end{aligned}
$$
于是
$$
 T^{a+1}B^n=\frac{(n+1)^2(n+2)\mathcal P_n(u_{a+1,n})
                              +n\mathcal Q_n(u_{a,n+1})}
                         {2n(n+1)^2(n+2)} .
$$
这直接把中间各权的生成向量写成两组允许的关系，连最高权空间维数都不用算。

## 2　独立核算

工作于有理函数域，令 $U=x_2/x_1,S=x_3/x_1$。对 $J$ 满足 $D J=E J=0$，设 $R_n=JC^n/L$。有
$$
  DC=UC,\quad DL=0,\qquad
  DE C=2U EC-SC-T,\quad DE L=U EL-SL .
$$
因此若记 $K=n S R_{n+1}+(n+1)T R_n$，则
$$
\begin{array}{ll}
 DR_n=n U R_n, & DK=nU K,\\
 DE R_{n+1}=(n+2)U ER_{n+1}-K,\qquad&
 ED R_{n+1}=(n+1)(S R_{n+1}+U ER_{n+1}),\\
 D^2E R_{n+1}=(n+1)(n+2)U^2 ER_{n+1}-2(n+1)U K,\quad&
 DED R_{n+1}=(n+1)U\big(nS R_{n+1}+(n+1)U ER_{n+1}-K\big).
\end{array}
$$
代入两行得 $\mathcal P_n(R_n)=n J C^n$ 以及 $\mathcal Q_n(R_{n+1})=-(n+1)^2(n+2)T J C^n$。交换 $x,y$ 时，$L,T$ 同时变号，$C$ 变 $B$，各行系数不变。保持 $J$ 固定，把两份相加即得第 1 节。分母只在这次拆项中用到，等式在多项式环内成立。

相邻脚本 test-two.py 以三枚独立平方零变量做行变换，在每种 $3\le m\le21, 1\le n<m$ 下取三组有理点直接复算两行和恢复式，共 $627$ 组，其中 $418$ 组的两行均为非零。这是对导子次序和标量的算例检查。
