# 整个典范平方五的范围。三次覆盖也有代数 K3 伙伴

**手证。** 设 $Y$ 为光滑极小复射影一般型曲面，$p_g=q=2$，$K_Y^2=5$，阿尔巴内塞映射满。则[问题 B](https://arxiv.org/pdf/1901.00193#page=2)有肯定答案，且对一切 $r\ge1$，$Y^r$ 的全部余维满足有理霍奇猜想。

由[第 132 份](./132-chen-incidence.zh.md)，有一个次数二的有理商
$$
                          g:Y\dashrightarrow M
$$
在二形式上为同构。故 $g^*$ 在超越二次上同样为同构。记 $N_Y$ 为从阿尔巴内塞二次拉回的正交补中再取超越部分。商图 $F=X/K$ 双有理于 $\operatorname{Km}(A)$，因为 $K$ 是交换于反演的平移群。于是 $M$ 中从 $F$ 拉回的超越部分和 $Y$ 中从 $A$ 拉回的超越部分恰好对应，$g_*$ 识别 $N_Y$ 与 $N_M$，交型倍率二。

再用[第 133 份](./133-sixfold-closure.zh.md)及[第 134 份](./134-twisted-transposition.zh.md)。得到实际代数对应
$$
                         N_Y\simeq T(S)_\mathbb Q
$$
交型倍率 $6m^2$。没有把这一数值视为有理平方。问题 B 只需有理 Hodge 同构。以下用其确切值来控制 K3 的交型。

$Y$ 的二次有理交型来自秩十三、符号 $(5,8)$ 的不定幺模格，故为 $U^5\oplus\langle-1,-1,-1\rangle$。底面三次拉回的交型为 $U^3(3)\simeq U^3$。据 [Penegini–Polizzi 命题 5.7](https://arxiv.org/pdf/1011.4388#page=26)，总有一条自交 $-3$ 的曲线被阿尔巴内塞收缩。它与底拉回正交。故按 Witt 消去，$N_Y$ 有理等距嵌入
$$
 U^2\oplus\langle-2,-6\rangle,
$$
因为从三份负单位中删去 $(1,1,1)$ 后可取 $(1,-1,0)$ 和 $(1,1,-2)$。$T(S)_\mathbb Q$ 的环境型乘 $6m^2$，双曲平面不变，其余为两份平方类 $-3,-1$。所以
$$
         T(S)_\mathbb Q\hookrightarrow
               U^2\oplus\langle-3,-1\rangle
                    \hookrightarrow U^3\oplus\langle-1\rangle.
$$
最后一箭头用第三个双曲平面表示 $-3$。

[第 126 份](./126-degree-two-four.zh.md)第一节因此给出 $S$ 同 $A$ 的全部混合幂。以从 $A$ 和 $S$ 来的对应加上 Tate 项覆盖 $Y$ 的各次有理上同调，取外积并用纯 Hodge 分裂，即得结论。此论证处理包括全分歧在内的全部 Chen–Hacon 成员，未声称不同 $Y$ 之间的所有混合积都满足同一结论。
