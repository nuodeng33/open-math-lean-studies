# 只检查两侧的单项消去条件，即可补全整个线性方块

[261](./261-rank-budget.zh.md) 的定理不预设每个项已经有某份来源。这里给出一个能**反向取回来源**的版本。[GateProof](./GateProof/AUDIT.txt) 中从 Gate.Data.forced 到 Gate.Data.exactLift 正是该版本。

取域 $K$ 上的任意线性映射
$$
    L\xrightarrow{\iota} E \xleftarrow{\partial} F,\qquad
    X\xrightarrow{d}Y\xrightarrow{q}V.
$$
只要求 $L$ 有限维。指定 $Y_0\subseteq Y$，以及递增子空间 $F_s\subseteq F,\ X_s\subseteq X$，从 $s=0$ 开始。构造
$$
   A_s=\iota^{-1}(\partial F_s),\qquad
   B_s=q(d X_s\cap Y_0).
$$
假设 $B_0=0,\ \bigcup A_s=L$。给定 $R:L\to V$。问是否存在两条线性箭头 $M:E\to Y,\ N:F\to X$ 满足
$$
 \begin{aligned}
       dN&=M\partial,&N(F_s)&\subseteq X_s\quad(\forall s),\\
       M\iota(L)&\subseteq Y_0,& qM\iota&=R .
 \end{aligned}                                                       \tag{1}
$$
图中箭头都允许有核，或有很大的余核。

**定理。** 存在 (1) 当且仅当
$$
                        R A_s\subseteq B_s\quad(\forall s).
                                                                    \tag{2}
$$
若存在，则总可以用 $\operatorname{rank}R$ 份如下特殊解相加取得一份解。第 $s\ge1$ 层的特殊解取自 $x\in X_s$、$dx\in Y_0$ 与 $g\in E^\vee$、$g(\partial F_{s-1})=0$，
$$
                   M=g\,dx,\qquad N=(g\partial)\,x .
$$
此处将一枚泛函乘以向量，表示以它为值方向的线性映射。若各级此类特殊解各有条数限制，可行性恰为 261 式 (2)，可行时最少条数仍是上述准确值。特别地，不收费时可选
$$
        \operatorname{rank}M=\operatorname{rank}R,\qquad
        \operatorname{rank}N\le \operatorname{rank}R .
$$
最后一句直接按构造的有限和与 $qM\iota=R$ 数秩即可。

**证明。** 给任意解，若 $\iota l=\partial z,\ z\in F_s$，则 $M\iota l=dN z\in dX_s\cap Y_0$，故 (2) 必要。反过来，先在每个正级给 $\dim L$ 的容量。每个长度正的区间都买得起最大秩，长度零的区间由 (2) 处理。因此 261 给出足量的允许项。若先给定预算且通过了区间检验，同样处理即可。

给其中一条 $l\mapsto f(l)u$，$u\in B_s,\ f|_{A_{s-1}}=0$。按定义可取 $x\in X_s$，$dx\in Y_0,\ qdx=u$。而 $f$ 通过 $L\to E/\partial F_{s-1}$ 的像因子化，在此商上延成泛函再拉回，即给 $g$，满足
$$
                      g\iota=f,\qquad g(\partial F_{s-1})=0.
$$
这里没有假定 $\iota$ 单射。这样的 $M,N$ 直接满足第一行。具体地，若 $j<s$，则 $N(F_j)=0$，若 $j\ge s$ 则 $x\in X_j$。第二行的输出就是该项。相加得证。反向每一份特殊解本来就是 261 的一条允许项，故预算条件也必要。

若将间隔全部折叠，只保留 $Y_0$ 中被 $d$ 命中的方向以及 $\iota L$ 中能被 $\partial$ 表示的方向，会丢掉同一份 $N$ 必须逐级保持的限制。此处 (2) 是这项相容性的完整检测，条数受限时则要保留全部区间。
