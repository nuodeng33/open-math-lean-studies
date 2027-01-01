# 在普通丛的自同态空间里直接求出循环

本页给主册 1331 的另一种正向取回。设 $R_m=\mathbb C[w]/w^m$，$P$ 为 $X_{R_m}$ 上一份实际丛，$X$ 光滑连通复射影。$E$ 为忘掉 $R_m$ 结构所得普通丛，仍写 $w$ 为它的移位。取 $M\in\operatorname{End}_{R_m}(E)$。所有 End 都指全局自同态。记
$$
       \mathcal N_m(C)=\sum_{a=0}^{m-1} w^{m-1-a} C w^a,\qquad
                             C\in \operatorname{End}_X E.
$$
因 $w^m=0$，它与 $w$ 交换。无需先让 $C$ 和 $w$ 交换。对每个 $0\le p\le\dim X$ 有等式
$$
                 [w^{m-1}]C_p(P,\mathcal N_m(C))
                                  = C_p(E,C).                         \tag{1}
$$
右边可用普通丛的代数循环给出。若 $E=\bigoplus_\lambda E_\lambda$ 是 $C$ 的广义特征丛分解，则
$C_p(E,C)=\sum_\lambda \lambda\operatorname{ch}_p(E_\lambda)$，由幂零部按像过滤并在光滑底用有限消解得出。

## 一　最高项的有限取迹

选光滑的 $R_m$ 平凡化，按基 $1,w,\ldots,w^{m-1}$ 将丛坐标分成 $m$ 份，各份都用闭层丛同一份 $(1,0)$ 联络。其相对 Atiyah 幂除以 $p!$ 的矩阵写成 $F(w)=\sum_j F_j w^j$。在普通丛上同一联络给出的相应矩阵正是 $F(w)$ 作用于上述 $m$ 份。写 $C_{uv}$ 为任意普通自同态的光滑块，编号从零开始。
在 $R_m$ 结构中，$\mathcal N_m(C)$ 的 $w^v$ 系数是
$\sum_{i=0}^v C_{i,i+m-1-v}$。这是向第零槽输入后直接按定义移动各项得到的。因此 (1) 两侧的代表同为
$$
                    \sum_{j=0}^{m-1}\sum_{i=0}^{m-1-j}
                                    \operatorname{tr}(C_{i,i+j}F_j).
$$

其实 $\mathcal N_m$ 的像正是经普通丛作常值拉回的因子分解之和。具体地，
$$
        E\longrightarrow E\otimes R_m,\qquad
        x\longmapsto\sum_a Cw^a x\otimes w^{m-1-a}
$$
与 $E\otimes R_m\to E,\ y\otimes w^b\mapsto w^b y$ 都为 $R_m$ 线性，复合正是 $\mathcal N_m(C)$。反向若经 $B\otimes R_m$ 分解，取第一箭头的 $w^{m-1}$ 坐标为 $C_1:E\to B$，第二箭头在第零槽上的限制为 $C_2:B\to E$。按交换性还原各坐标，原复合就是 $\mathcal N_m(C_2 C_1)$。

## 二　逐层下降，不要求一次完全分解

对目标 $[w^j]C_p(P,M)$，先限制到 $l=j+1$ 层。记 $P_l=P\bmod w^l$，$M_l$ 为相应的自同态，$E_l$ 为忘掉参数后的丛。允许把 $M_l$ 换成与之相差有限个 $R_l$ 线性自同态交换子的和的任一自同态，因为插入迹按循环性及 Atiyah 类的自然性杀掉交换子。

只须解一组线性方程，寻找普通自同态 $C$，使
$$
                \pi_l C\iota_l=M_l\bmod w,\qquad
 \pi_l:E_l\to P_1,\quad
 \iota_l:P_1\xrightarrow{\ w^{l-1}\ }E_l .                             \tag{2}
$$
其中 $\iota_l$ 用任意提升再乘 $w^{l-1}$。若解得，则 $M_l-\mathcal N_l(C)$ 的像落在 $w E_l$，且它杀死 $w^{l-1}E_l$。按
$E_{l-1}\simeq w E_l$ 取回，得 $P_{l-1}$ 的真实自同态 $M'$。于是
$$
         [w^{l-1}]C_p(P_l,M_l)
                 = C_p(E_l,C)+[w^{l-2}]C_p(P_{l-1},M').              \tag{3}
$$
从局部自由基中对 $M_l-\mathcal N_l(C)$ 每项除以一次 $w$ 即可验证。一直降到一层时只剩普通丛的自同态。因此各步均通过便取得目标的一份有限复线性代数循环表达。如果目标贝蒂有理，在这些有理陈类中解一次有理线性方程即可取回有理循环。所有逐层线性条件可同时列出，不要求预选的某一步解一定能走到底。

特别，对 [201](./201-seven-layers.md) 的特殊抽取只须看 $l=2$。记 $A=\operatorname{End}_X E_2$。若允许先扣除交换子，则检验是
$$
            w M_2\ \in\ w A w+
              w\,\operatorname{span}\{[C,D]: C,D\in A,\
                                      [C,w]=[D,w]=0\}.               \tag{4}
$$
这是因为 $w$ 把 $E_2/wE_2$ 同构到 $wE_2$。此处 $wM_2$ 已忠实记录 $M_2$ 的闭层值，不能将 $wAw$ 随意替换为所有像在 $wE_2$ 的箭头。前者要求同一枚普通全局自同态同时处理两边。

本页给出了接到普通丛的充分条件与具体输出，尚未说明带号方向能取到满足 (2) 或 (4) 的表示。
