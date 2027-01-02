# 476　被选支与未选支的射影次数为何会相差一个大参数

沿 [473](./473-root-flags.md)–[475](./475-two-graphs.md)。底嵌入仍由 $L^2$ 给，$h=c_1(L^2)$。用额外形式一次类 $u$ 定义
$$
 \begin{aligned}
 P_\lambda(u)&=\det\big(c_{\lambda_i-i+j}(\Omega\otimes\mathcal O(u))\big)
                     =\sum_{l=0}^p P_l u^{p-l},\\
 P_l&\in\mathrm{CH}^l(S),\qquad
 C(u)=c_d(\Omega\otimes\mathcal O(u))
                      =\sum_{a=0}^d c_a(\Omega) u^{d-a}.
 \end{aligned}
$$
$\mathcal O(u)$ 代表陈根加上 $u$，不要求 $S$ 自身另有一条线。记 $\delta_\lambda$ 为 $B_\lambda$ 在根参数 $\mathbf P^{N-1}$ 中的闭包次数；$D_\lambda^\pm$ 依次记被选支、未选支在 $\mathbf P(K)$ 上的闭像次数，正负记号按 475 的 (2)，并非把同一支换层两次。则有三条等式
$$
 \begin{aligned}
 \delta_\lambda&=\int_S\sum_{l=0}^p P_l c_{d-l}(\Omega),\\
 D_\lambda^+&=\int_S\sum_{l=0}^p P_l\binom{N-1}{d-l} h^{d-l},\\
 D_\lambda^++D_\lambda^-&=\delta_\lambda\binom{N-1}{d}\int_S h^d.
 \end{aligned}                                                        \tag{1}
$$
两份 $D$ 也分别是逐个根标号的普通射影图次数。

## 一　两个射影底上的旗积分

将 473 的关联放在 $S\times\mathbf P^{N-1}\times\mathcal F$，恢复 $c_i=0$ 的位置，各项仍由同一满秩线性映射切出，开部稠密。写 $\xi$ 为射影参数一次类，原 $\omega_c(x)=0$ 的零点取 $C(\xi)$，沿旗积分如 474 取 $P_\lambda(\xi)$。到 $B_\lambda$ 泛一次，故总次数是 $C(\xi)P_\lambda(\xi)$ 中 $\xi^p$ 的系数在 $S$ 上的积分。得首式。

再看全部标记的光滑联合图 $p_T:\widehat S\to S$ 及主册 1787 的秩 $N$ 丛 $F$，取 $\mathbf P_{\widehat S}(F)$ 的一次类为 $v$。此处 $c$ 为 $F$ 的线性函数组，向 $\ker\omega$ 满，故已有 $\omega_c(x)=0$，增加 473 的旗条件仍为射影丛开部的闭补齐。具体在旗簇和 $\widehat S$ 的积上，$D_c(x)|_{L_b}$ 的 $bd$ 个线性条件独立，故闭关联不可约，且非零根开部稠密。沿旗投影的像类因此为 $\sum_l p_T^*P_l v^{p-l}$。

由 475，往 $\mathbf P(K)$ 及逐项开根模型推前的泛次数都是一，射影一次类都拉回成 $v$。故被选支次数为
$$
                    \int_{\widehat S}
                           \sum_l p_T^*P_l\,s_{d-l}(F).
$$

主册 1788 的交数计算在此给出
$$
                       (p_T)_*s_i(F)=\binom{N-1}{i}h^i .
$$
确实 $s(F)=(1+p_T^*h)^{-1}\prod_i(1+2b_i)$，$b_i$ 来自核线的射影一次类。任意 $j\le d$ 个不同 $b_i$ 的积推下就是 $(h/2)^j$。可对每位置取一般铅笔值。固定这些位置后再先选择一般行及一般值，在 $S$ 上得真交，交于任一基点集的部分维数低于 $d-j$。在 $\widehat S$ 上这些线丛都无基点，故也没有顶维分量落在固定的例外内。于是推下恰为上述交积。最后按二项式交替和得所写的 $s_i$ 式，代入即得 (1) 第二行。

## 二　全部标记的总和

在同一射影丛中令所有 $c_i$ 同时为零的子丛余维 $N-d>p$，可先删掉，不改余维 $p$ 的 Chow 群。余下向根参数射影空间有态射，一次类拉回为 $v$。参数闭集 $\overline B_\lambda$ 的逆像仍只有两份顶维分量。理由是按 474 用带旗单点和带旗相异点的两套关联，保留 $\widehat S$ 上的额外标记，允许部分 $c_i=0$。每套仍是前面秩数的射影丛，去 $c_i$ 全零后添取仿射丛，且原全非零部分稠密。

两支各在一般点横截且重一，所以它们在射影丛中的和正为 $\delta_\lambda v^p$。按第一节推下即得末式。

## 三　大幂的比例

令 $L=H^k$，$k\to\infty$，其余起始资料固定。令 $a_\lambda$ 为对 $d$ 个陈根全置一时 (1) 所用陈行列式的值。它严格正。一个直接的说明是，在普通 $d$ 行 $r$ 列矩阵的射影空间中取 473 的秩条件，所得非空不可约余维 $p$ 子簇的次数正是 $a_\lambda$，按 474 的同一旗积分计算即可。这里普通矩阵总数 $dr>p$。

$P_\lambda(u)$ 的最高 $k,u$ 总次项是 $a_\lambda(h+u)^p$，而 $C(u)$ 的相应项是 $(h+u)^d$。故
$$
 \delta_\lambda\sim a_\lambda\binom{p+d}{d}\int_S h^d,\qquad
 D_\lambda^+\sim a_\lambda\binom{N-1}{d}\int_S h^d .
$$
第二式中 $l>0$ 的积分至多按 $k^d$ 增长，二项系数的 $N$ 次数却较小。再用 $N\sim\int_S h^d/d!$，得
$$
           \frac{D_\lambda^-}{D_\lambda^+}
                     \sim d!\binom{p+d}{d}\,N .
$$
两份支撑在开二盖上给相反等量的 Chow 类，其**射影次数比**却可任意大。若还要求 475 式 (2) 的非零检出，采用 473 所述交数非零的输入。
