# 在射影商里同时拆出所有大块。回到真实群时不假设扩张分裂

继续 [160](./sum-orbit-socle.md) 的 $G,Z,\bar G,E,T,J_i$。设 $d\ge2$，$A=\log(2d)(1+\log\log(3d))$。下面构造
$$
              Z\ \le C\ \le D\ \trianglelefteq G
$$
各在 $G$ 正规，使
$$
 \begin{gathered}
     |C|\le |Z|d^2,\qquad C/Z\subset Z(D/Z),\qquad \log[G:D]\ll A,\\
          D/C\simeq\prod_\nu D_\nu,\qquad
                 D_\nu\twoheadrightarrow S_\nu,\quad
       S_\nu\text{ 为非交换单群},\quad
                     \prod_\nu|\ker(D_\nu\to S_\nu)|\le d^{O(1)} .
 \end{gathered}                                                     \tag{1}
$$
共轭时全部 $D_\nu$ 和各自的核按相同置换搬运。如此才能直接应用 [159](./sum-orbit-paired.md)，在同一批交上用固定的共同倍数。

## 一　先在全部线性像中取同时出现的主因子

将 $J_i$ 各自按 [157](./sum-orbit-linear.md) 第二节分成 $t_i$ 个维数 $c_i$ 的本原块，$a_i=t_i c_i$，以 $B_i$ 记该块稳定子在块上的本原像。取 157 式 (2) 中的正规拟单群（或平凡群），记为 $L_i\trianglelefteq B_i$。

在 160 的单射中置
$$
       M=(\bar G/E)\cap(\operatorname{Inn}(T)\times\prod_i L_i^{t_i}).
$$
这是正规子群，其指数由外自同构项及 $\prod_i t_i!\,[B_i:L_i]^{t_i}$ 控制，对数至多 $O(A)$，因为 $\sum_i a_i\log p_i\le 2\log d$。其中第一项 $T$ 全在，故有 $M=T\times M_1$。$M_1$ 在第 $i$ 个直和的各块上的投影正规于该处的 $B_i$，因此或为 $L_i$，或在其中心。这里用到 $\bar G/E$ 投到 $J_i$ 是满的。各中心阶的乘积至多 $d^{O(1)}$。

模去全部中心，只记录满投影的各个位置。所得是非交换单群的次直积，故按若干组分块，每组是全对角，组间是直积。确实归纳投去最末一个简单因子，核在此因子内正规，非平凡时该位置是新的独立因子，否则末位置由先前直积满射给出，而这样的满射正好由一个因子的同构给出。两个位置同组当且仅当在这两位置上的联合像不满，故这一分组在 $G$ 的作用下不变。

在 $M_1$ 中取每个全对角简单因子的原像的最后导群。它仍满射到该因子，核在中心，其余位置都取单位，故它是拟单群。在组内各位置它映满 $L_i$，因为像乘中心等于 $L_i$，取导群后仍须是 $L_i$。不同组的这些提升支撑不交，组成直积。乘上 $T$ 得到的 $M_*\le M$ 在 $\bar G/E$ 正规，额外指数至多为先前的全部中心阶之积。

## 二　再把小的交换核分派回去

写 $M_*=\prod_\nu S_\nu^*$，其中包括每一枚 $T_j$，$S_\nu$ 表示其非交换简单商。按上节那些发生满投影的块，分解
$$
                        E=E_0\oplus\bigoplus_\nu E(\nu),
$$
其中 $E(\nu)$ 为 $S_\nu^*$ 占有的向量空间块的直和，$E_0$ 为其余全部，原有 $T_j$ 上取零。$S_\nu^*$ 仅作用在 $E(\nu)$，在它上面的不变量和余不变量都为零。逐块看 $L_i$ 的不动空间在 $B_i$ 下不变，由本原块的不可约性及 $L_i$ 的非平凡忠实作用知其为零，在对偶上也相同。此分解整体在 $G$ 作用下不变，各份 $E(\nu)$ 按对应方式搬运，$E_0$ 单独不变。

令 $D$ 是 $M_*$ 在 $G$ 中原像，$C$ 为 $E_0\le\bar G$ 在 $G$ 中原像，则 $C/Z$ 在 $D/Z$ 中心。写 $Q=D/C$，有正合列
$$
             1\longrightarrow V'=\bigoplus_\nu E(\nu)
                    \longrightarrow Q\longrightarrow\prod_\nu S_\nu^*
                    \longrightarrow 1 .
$$
取第 $\nu$ 份在 $Q$ 中原像的最后导群 $D_\nu$，它完全且仍映满该份。给 $\nu\ne\mu$，交换子 $[D_\nu,D_\mu]\subset V'$。在模掉 $E(\nu)$ 后，$D_\nu$ 中心化核，故固定 $D_\mu$ 的一个元素，取交换子是从 $D_\nu$ 到 $V'/E(\nu)$ 的同态，从而为零。互换得到这两个导群交换。

又由无余不变量，$[D_\nu,V']=E(\nu)$，且 $D_\nu\trianglelefteq Q$，故 $E(\nu)\subset D_\nu$。反过来 $D_\nu\cap V'$ 被其余各份作用固定，必在 $E(\nu)$ 中。故 $Q$ 是这些 $D_\nu$ 的内直积，因它们已在商中给出直积，在核中又是互补的直和。各份向 $S_\nu$ 的核阶为 $|E(\nu)|\,|Z(S_\nu^*)|$，乘积已在所需范围内。全部子群及核随 $G$ 共轭搬运，遂得 (1)。
