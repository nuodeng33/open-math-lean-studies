# 九处双交和一张零行和、零列和的表。两张新部中的全部中间项都有读数

沿 [505](./505-third-star.md)。在
$\mathcal X\times_{\mathbf A^1_s}\mathcal X$ 上沿中心的 $H\times H$ 吹起，得到 $\mathcal P$。该中心在不同时为两处双交的位置只是 Cartier 或空。双交成对的九个位置各有模型
$$
                     xy=uv=s,\qquad \text{吹起 }(x,u).
$$
用 $u=ax$ 即得 $y=av,\ s=xav$，另一图 $x=bu$ 即得 $v=by,\ s=uby$，与 [normal 285](../PeriodTest/285-pair-carrier.md) 同。各对的 $F_i\times F_j$ 两两不交。因此中心有以下光滑分量，均重数一。

1. $H\times H$ 沿九份 $F_i\times F_j$ 吹起。
2. 各 $B_i\times B_j$ 沿相应一份 $F_i\times F_j$ 吹起。
3. 其余 $H\times B_j$ 和 $B_i\times H$ 不改。

头两项各在对应位置共享一张例外 $E_{ij}\simeq F\times F\times\mathbf P^1$。两份三盖自同构和两份二盖换层分别延为整族自同构，因都保持中心。

## 一　相容性要求所有九处合起来

写 $c_i$ 为 505 的三个 Fourier 系数，$c_0=1$，故 $\sum_i c_i=0$。给
$a\in V\otimes V\subset H^2(F\times F,K)$，在头两项用同一份
$$
              c_i c_j\, (j_{ij})_* p_{ij}^*a ,
$$
其中 $p_{ij}$ 忘掉例外射影线，$j_{ij}$ 是相应例外包含。在第一项取九份之和，第二项各取一份，第三项皆给零。

这是一份相容表。两边限到 $E_{ij}$ 均给 $-c_i c_j$ 乘射影线的点类和 $a$ 的积。在第二项与第三项的交上，出现的是 $H^1(F)\to H^3(S_0)$ 的推前，故为零。在第一项与第三项的交上则必须求和。以 $H\times F_j$ 为例，在其中 $F_i$ 的嵌入是 $F\times\{e_i\}\subset H$，故每份给同一项 $a$ 乘 $[e_i]$，再乘系数 $c_i c_j$。所用各点在 $H^2(E)$ 中相同，故合计为零。另一方向用同样的列和。以上限制用的均是与各例外横交的相邻分量。

由正规交叉中心的分量 Čech 谱序列，可将此表提升到中心四次。确实各层为光滑射影，第二页起微分换权，故零列的一次微分核就是分量限制像。再投到两槽各自 $(-,\chi)$，赋值未改。邻近纤维只在二次有二盖负部，故特殊化得到
$$
                J_\chi:V\otimes V\longrightarrow W_\chi\otimes W_\chi.
$$

## 二　两端配对

与共轭侧作交，得到
$$
               \int J_\chi(a) J_{\bar\chi}(a')
                        =-18\int_{F\times F} aa'.                    \tag{1}
$$
因为每个位置两边的例外自交各给负一，系数与对应逆系数相乘为一。右侧非退化。同时它与 $D_{\bar\chi}^{\otimes2}$ 配零。那些类可先从两份单槽中心提升再在解消上取积，逐分量均是吹起前的类拉回，而例外推下为零。

取 505 的分块，记 $e_1,\ldots,e_4$ 为 $A_\chi$ 的基，$f_i=Ne_i$，置
$$
       Z_\chi=\left\langle
                 e_i\otimes f_j-f_i\otimes e_j
                            \right\rangle_{1\le i,j\le4}.
$$
在两槽的单值对数 $N\otimes1+1\otimes N$ 的核中，除 $D_\chi^{\otimes2}$ 外只剩
$$
    D_\chi\otimes R_\chi,\quad R_\chi\otimes D_\chi,\quad
                    R_\chi\otimes R_\chi,\quad Z_\chi .
$$
这可直接分块求核，$A_\chi\otimes A_\chi$ 上箭头单。前三项与共轭侧的核全配零。故 (1) 迫 $J_\chi$ 投到 $Z_\chi$ 为单，尺寸同为十六，必满。改变中心提升造成的差在各分量上均为零，故由双槽模型的局部不变圈定理，它与全部共轭侧不变量配零，不影响此结论。

## 三　恰有一份非零顶次

用二十二个旧槽、四个椭圆中央槽、四个双槽，得到
$$
 \begin{split}
      K_0^{\otimes22}\otimes (V\otimes L_\chi)^{\otimes4}
          \otimes(V\otimes V)^{\otimes4}
                \longrightarrow\bigwedge^{34} W_\chi.               \tag{2}
 \end{split}
$$
它按单槽提升与 $J_\chi$ 外积后再反对称。取 $K_0,V\otimes L_\chi$ 各自的一组基，再取 $Z_\chi$ 中四枚
$e_i\otimes f_i-f_i\otimes e_i$ 的原像。外积中这四份给非零的 $\pm2^4$ 乘共同顶项（按外代数乘法），没有其它可能相消的项。因为要填满四份 $A_\chi$，每个双槽都必须使用 $Z_\chi$ 项。此时 $R_\chi$ 也已填满，单槽提升的误差同样不能再出现。

因此 (2) 非零且独立于提升选择。换一套 $D_\chi$ 的补标架不改变外积本身。下一份按 $V$ 的普通单值选定给出非零的**实际整批**测试。
