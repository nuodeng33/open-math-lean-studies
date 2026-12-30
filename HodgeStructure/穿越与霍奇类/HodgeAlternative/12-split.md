# 两个重点的交数，只有一次分裂能留下两枚二次标记

沿[第十一份](./11-trace.md)，记该份右端的创生指数向量为
$$
                 \mathcal F=
           \exp\!\left(\sum_{j\ge1}
                 \big(q_j(1)/j^2+q_j(\mathbf p)\big)\right)|0\rangle.
$$
再令 $\mathcal F(s)=e^{s\delta}\mathcal F$，这里指数通过希尔伯特概形上的杯积作用。记 $u,v\ge1$，$n=u+v$。对任意 $a,b\in H^2(S,\mathbb Q)$ 有
$$
 \begin{aligned}
     \int_{S^{[n]}}\mathcal F(s)\,
          q_u(a)q_v(b)|0\rangle
       &=(-1)^n uv\, B_{u,v}(s)\int_S ab ,\\
     B_{u,v}(s)&=-\frac{s(s+1)}{u+v}
          \binom{u(s+1)-1}{u-1}\binom{v(s+1)-1}{v-1}.
 \end{aligned}                                                       \tag{1}
$$
左端只用权 n、余维 n 的分量。特别是 $u=v=k$ 时没有另外的二倍数。

## 一　正规化与两份递推

采用 [Nakajima 生成元及转置符号](https://msp.org/gt/2024/28-8/gt-v28-n8-p06-p.pdf#page=31)。在正指标的创生多项式上，杯乘半例外除子 $\delta$ 有两种操作。

* 将两枚长度 i 和 j 的标记合成一枚长度 $i+j$ 的标记，标记类取杯积。按有序对求和，每项系数 $ij/2$。
* 将一枚长度 $i+j$ 的标记分成长度 i、j 的两枚，标记类沿曲面对角推前。按有序分拆求和，每项系数 $-(i+j)/2$。

这是 [Lehn 定理 3.10](https://arxiv.org/pdf/math/9803091#page=22) 在 K3 上的形式。他的边界算子为结构层的重言丛的一陈，即 $-\delta$。与两个创生算子的双重交换子给出合并项；对真空的单交换子是负的正指标 Virasoro 分拆，给出第二项。曲面的典范类为零，无其余项。长度二时 $\delta=q_2(1)|0\rangle/2$，可以直接核对总号。

只含单位标记的部分是
$$
                      \exp\left(\sum_{j\ge1}J_j(s)q_j(1)\right)|0\rangle.
$$
因为分拆增加曲面标记的总余维二，合并不改变它，单位部分只使用合并。将指数代回上面两条规则，得
$$
                J_j(0)=1/j^2,\qquad
             J'_j=\frac12\sum_{i+l=j} il\, J_i J_l .               \tag{2}
$$
这是形式微分方程，按 s 的次数唯一确定初值解。

再取恰含两枚二次上同调标记、其余均为单位的部分。设 $\sum_\nu a_\nu\otimes b_\nu$ 为曲面对角类的二次乘二次分量。它等于上述单位指数向量再乘
$$
              \frac12 \sum_{i,j\ge1} B_{i,j}(s)
                       \sum_\nu q_i(a_\nu)q_j(b_\nu)                \tag{3}
$$
的创生多项式，其中 $B_{i,j}=B_{j,i}$。确实要留下这两枚标记，只可能从全单位出发分拆一次，再允许与单位合并。初始点类不能分裂出所求两枚二次标记，因分拆会把总标记余维升到四。

代入规则，两个不带标记的因子合并的贡献已由 (2) 消掉。于是 $B_{u,v}(0)=0$，且
$$
 B'_{u,v}=-(u+v)J_{u+v}
       +\sum_{i+l=u}i l J_i B_{l,v}
       +\sum_{i+l=v}i l J_i B_{u,l} .                              \tag{4}
$$
按 Nakajima 配对，一枚长度 i 给 $(-1)^{i-1}i$。将 (3) 与题给创生单项式求交，两种收缩恰消掉 $1/2$，即使 $u=v$ 也如此。因此只需解 (4)。

## 二　特征线与两变量系数

置
$$
         A(z)=\sum_{i\ge1} i J_i z^i,\qquad
           B(z,w)=\sum_{u,v\ge1}B_{u,v} z^u w^v .
$$
由 (2)、(4) 得
$$
 \partial_s A=A(z)\,z\partial_z A,\qquad
 (\partial_s-A(z)z\partial_z-A(w)w\partial_w)B
                       =-\frac{w A(z)-z A(w)}{z-w}.
$$
初态 $A(z)=-\log(1-z)$，$B=0$。以 $x,y$ 为初始坐标，沿
$$
                  z=x(1-x)^s,\qquad w=y(1-y)^s
$$
有 $A(z)=-\log(1-x)$，$A(w)=-\log(1-y)$。因沿线对 $\log(z-w)$ 的导数为 $(-z A(z)+w A(w))/(z-w)$，直接得到
$$
                 B(z,w)=\log\frac{z-w}{x-y}
                               +s\big(A(z)+A(w)\big).
$$
对数的比值是常数项一的形式幂级数，故无分支选择。

只取两指数均正的项。在先对 w 展开的 Laurent 级数中，$\log(1-w/z)$ 无所需项，剩下的混合项来自 $\sum_{j\ge1}(y/x)^j/j$。由 Lagrange 反演，对非零整数 a 及 $u>0$ 有
$$
                   [z^u]x^a=\frac a u
                        \binom{(s+1)u-a-1}{u-a}
$$
其中下指标负时为零。负 a 的情形也可用形式留数换元直接验证。故
$$
      B_{u,v}=-\frac1{uv}
               \sum_{j=1}^{v}j\, C_j,\quad
           C_j=\binom{(s+1)u+j-1}{u+j}
                           \binom{(s+1)v-j-1}{v-j}.
$$

置 $R_j=(u+j)((s+1)v-j)C_j$。相邻项满足
$$
               R_{j+1}=((s+1)u+j)(v-j)C_j,\qquad
                   R_j-R_{j+1}=js(u+v)C_j .
$$
从 $j=0$ 累加到 v，因 $R_{v+1}=0$，得式 (1)。先在 $\mathbb Q(s)$ 中相除，最后两边都是多项式，故包括 $s=0$。对于 $u=v=k$，所测系数简化为
$$
          -\frac k2\,s(s+1)
                       \binom{k(s+1)-1}{k-1}^2 .                    \tag{5}
$$
这正是[第十份](./10-three.md)用有限域参数保证不消失的值。
