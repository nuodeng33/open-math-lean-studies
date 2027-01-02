# 节点本原交三　用一枚极大平面差检验任意向量丛的顶陈类

在复数域取有理系数。给光滑连通射影 $T$ 上一份秩 $r\ge1$ 的向量丛 $R$ 和一张子丛旗标
$$
             A\subset F\subset U\otimes\mathcal O_T,\qquad
               F/A=R,\quad \dim U=h,\quad \operatorname{rk}A=a\ge1.
$$
记 $G=((U\otimes\mathcal O_T)/F)^\vee$，$V=A\oplus G$，$v=h-r$。则 $V\subset(U\oplus U^\vee)\otimes\mathcal O_T$ 是秩 $v$ 的迷向子丛，取标准双曲型。用参数化直线的约定，得到
$$
          T\xleftarrow{\ \pi\ } S=\mathbf P_T(V)
                   \xrightarrow{\ f\ } Q=Q(U\oplus U^\vee)
                                    \subset\mathbf P^{2h-1}.
$$
写 $H$ 为超平面类，$\xi=f^*H$，并置
$$
            \delta=2[\mathbf P(U)]-H^{h-1}.
$$
这是两族极大平面之差，$H\delta=0$。可直接用两族相交于同一超平面截面的变形，或用光滑分裂二次曲面的 Chow 胞腔与交数定出。

**工作公式。** 在 Chow 群中
$$
              \pi_* f^*\delta=(-1)^{a+r+1}c_r(R).                     \tag{1}
$$
而且 $f^*\delta$ 在同调中为零当且仅当 $c_r(R)$ 在同调中为零，两侧都改为数值零也等价。下述可用任意固定复线性变换将 $Q$ 化成第一份的标准平方和二次曲面。

## 一　先算超额丛

$S$ 中 $f^{-1}\mathbf P(U)$ 按概形恰为 $\mathbf P_T(A)$，因其方程是线到 $G$ 的零投影。记这张射影丛上的重言线为 $\lambda$。它在 $S$ 中的法丛为 $\lambda^\vee\otimes G$，省略从底的拉回。$\mathbf P(U)$ 在 $Q$ 中的法丛拉来则是
$$
                         \lambda^\vee\otimes(U/\lambda)^\vee .
$$
确实在射影空间中法向给 $\lambda\to U^\vee$，落在二次曲面还要使协向量在 $\lambda$ 上消失。两者由自然包含联系，超额丛为
$$
                         \lambda^\vee\otimes(F/\lambda)^\vee ,
$$
秩 $a+r-1$。因此若 $\pi_A:\mathbf P_T(A)\to T$，由超额交公式
$$
       \pi_* f^*\delta=
          2\pi_{A*}c_{a+r-1}\!\left(\lambda^\vee\otimes
                                  (F/\lambda)^\vee\right)-s_r(V),       \tag{2}
$$
其中 $s(V)=1/c(V)$；确实 $h-1=(v-1)+r$。

## 二　部分分式消去所有低阶误差

记 $x_i$ 为 $A$ 的形式陈根，$1\le i\le a$，$y_k$ 为 $R$ 的形式陈根，$1\le k\le r$。先在独立变量域内作对称多项式运算，再代回 Chow 环，不在后者除以零因子。积分 $\pi_{A*}$ 取关于 $c_1(\lambda^\vee)$ 在模去 $\prod_j(z+x_j)$ 后的 $z^{a-1}$ 系数。

故拉格朗日插值给 (2) 首项
$$
       2\sum_i
          \frac{\prod_{j\ne i}(-x_i-x_j)\prod_k(-x_i-y_k)}
               {\prod_{j\ne i}(x_j-x_i)} .                           \tag{3}
$$
这里在 $z=-x_i$ 处，$F/\lambda$ 的根取所有其它 $x_j$ 及全部 $y_k$，也可用 $c(F)/(1-z)$ 的分次系数计算。

因 $c(G)=1/c(F^\vee)$，Segre 级数为
$$
    s_t(V)=\prod_i\frac{1-x_i t}{1+x_i t}\prod_k(1-y_k t).
$$
把它拆为多项式部分及分母 $1+x_i t$ 的简单分式。多项式部分次数为 $r$，最高系数为 $(-1)^{a+r}\prod_k y_k$。第 $i$ 份简单分式的分子为
$$
           2\prod_{j\ne i}\frac{x_i+x_j}{x_i-x_j}
                       \prod_k\frac{x_i+y_k}{x_i}.
$$
乘以 $(-x_i)^r$ 即为它的 $t^r$ 系数，正是 (3) 的第 $i$ 项。代入 (2) 后只余多项式部分的最高系数取负，证得 (1)。

## 三　顶项决定所有项

在射影丛上有恒等式
$$
     f^*\delta=\pi^*(\pi_* f^*\delta)
         \left(\xi^{v-1}+\pi^*c_1(V)\xi^{v-2}
                       +\cdots+\pi^*c_{v-1}(V)\right).               \tag{4}
$$
确实把左边写成 $\xi$ 的次数小于 $v$ 的多项式，首项系数就是括号外的一份推前。

由于 $\xi f^*\delta=0$，将此多项式乘 $\xi$ 后，按射影丛关系与 $\xi^v+c_1(V)\xi^{v-1}+\cdots+c_v(V)$ 的同倍数比较所有正次系数即得 (4)。由 (1)、(4) 和推拉的投影公式即得两项等价。特别不需要假设 $T$ 上数值等价和同调等价一致。
