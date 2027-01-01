# 两个局部计算的 Lean 范围

[HiggsBlocks](./HiggsBlocks/) 只接 [225](./sum-higgs-block.md) 的二读数模型与 [232](./sum-higgs-three-end.md) 的幂换底分次测试。

## 一　半扭下降

[recover](./HiggsBlocks/HbReturn.lean) 用有理向量空间 $W,Z$ 和三条线性箭头
$$
          N:W\to W,\qquad R:Z\to W^2,\qquad S:W\to Z .
$$
要求 $N$ 幂零、$RSv=(-v-Nv,v)$，且 $K\subset Z$ 上 $R$ 的两列相同。几何输入为 $W=\operatorname{im}(T-1)$ 上的 $N=T-1$，$Z$ 为抛物余圈，$K$ 为余边，$R$ 读取两圈的值，$S$ 只填这两处。取 225 中所列半扭的逆向，令
$$
     \delta=A-B,\quad (A,B)=Rz,\qquad \widetilde U z=z+S\delta(z).
$$
于是二读数变为 $(A+T(B-A),A)$，边界 $A+TB$ 不变。逐项核对在 $K$ 恒等及下降。设 $U$ 是在 $Z/K$ 上的诱导，$E$ 为 $S$ 的投影。结论含 $E$ 单，$\operatorname{im}(U-1)=E(W)$，每一项都能唯一减去 $E$ 的一值而成不动向量，
$$
             UE=-E-EN,\qquad
       \ker\bigl((-(U+1))^j\bigr)=E(\ker N^j)\quad(j\ge0).
$$
这里不需预给单块维数。真正余圈满足输入、以及具体 $N$ 为一块的事实仍据 225。

## 二　碰撞端点的重数与移位

在 [HbExponents](./HiggsBlocks/HbExponents.lean) 里按十二次根逐行填 $P_1,Q_3$ 的双端指数，前者取长度八，后者按对称三次幂的四个符号和给重数，按长度三填零。逐对相加后按正负号分离，再按平方、统一负号及零端求逆落到六次根上。[corner](./HiggsBlocks/HbAuditMath.lean) 核对相加后无绝对值大于一的项、两张实际计数表及三步的移位障碍。

[floor_limit](./HiggsBlocks/HbLadder.lean) 允许五个分次各有未知六色表。第一、三档与中档同维，由同一步长平移取得。第零、四档各两枚，分别按该步长能接入相邻档。无穷端另给最外两档的四枚都为负号。结论是这些非负整数条件互不相容，包括模六步长为零。单值双端指数为何给出这个输入、最高档的极限、邻档首项的等变性仍是几何手证。
