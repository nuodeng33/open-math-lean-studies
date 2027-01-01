# 外幂像与全一般线性群之间没有中间 Lie 代数

设 $R>2m,\ m\ge2$，$V$ 为 $R$ 维复空间，$W=\Lambda^m V$，$\rho$ 为外幂作用。若
$$
      d\rho(\mathfrak{gl}(V))\subseteq\mathfrak h
                           \subseteq\mathfrak{gl}(W),
$$
则 $\mathfrak h$ 只能等于其中一端。以下给出直接验证，用于判别任意一份新增张量的稳定子。

## 1. 外幂算子中的不可约块

由 $\operatorname{End}W=\Lambda^m V\otimes\Lambda^{R-m}V\otimes\det(V)^{-1}$ 及 [Pieri 公式](https://www-math.mit.edu/~apost/papers/LR.pdf#page=4)，有无重数分解
$$
         \operatorname{End}W=\bigoplus_{j=0}^m L_j,\qquad
         \text{最高权}(L_j)=(1^j,0^{R-2j},(-1)^j).
$$
$L_0\oplus L_1$ 即所给的小 Lie 代数。$\mathfrak h$ 对该代数的伴随作用稳定，故为若干整块之和。

记 $c_i$ 为左外乘基向量，$a_i$ 为以相应对偶向量作内乘。$c_i c_j+c_j c_i=a_i a_j+a_j a_i=0$ 且 $a_i c_j+c_j a_i=\delta_{ij}$。对两组大小 $j$ 的指标 $I,J$，令
$$
                    X_{I,J}=c_{i_1}\cdots c_{i_j}
                                         a_{j_j}\cdots a_{j_1},
$$
各组按递增编号，先在整个外代数上计算再作用于 $W$。这是从 $\operatorname{End}(\Lambda^j V)$ 到 $\operatorname{End}W$ 一份等变映射给出的矩阵单位像。故只落入前 $j+1$ 块。当 $I,J$ 不交时其权有 $j$ 个正指标，较低各块无法出现这一权，故只落在 $L_j$。它非零，因为可另选 $m-j$ 个不动指标。

## 2. 任意额外块都迫出第二块

若已有 $L_m$，则不交 $m$ 元组间的矩阵单位均在，沿不交图取括号即得全体，如[第 186 份](./186-a-single-pencil.zh.md)。若有 $L_j$，$2\le j<m$，取不交 $I,J$ 各 $j$ 元，取 $a,b\in I$ 不同，再取两枚不同指标 $u,v$ 在 $I\cup J$ 外。令 $n_i=c_i a_i$，在基 $m$ 元组上它是指示第 $i$ 个指标被占用的对角算子。

对角算子
$$
                       D=(n_a-n_u)(n_b-n_v)
$$
在 $L_2$ 内。它由四份二位置算子 $X_{P,P}$ 线性给出，所以没有更高块。又在交换 $a,u$ 或 $b,v$ 时均取反，故与恒等及每个 $n_i$ 迹正交，与非对角的矩阵单位像迹正交。因此它对最初两块均无分量，因迹型在标量块及单 Lie 代数像上非退化。

现取 $[X_{I,J},X_{J,I}]$。这是一个对角算子，在恰含 $I$ 而不交 $J$ 的位置取一，反过来取负一，其它为零。与 $D$ 的迹配对为
$$
                \binom{R-2j-2}{m-j}-\binom{R-2j-2}{m-j-2}>0 .
$$
首项计入 $u,v$ 均不出现，第二项计入它们均出现。负下标时取零。正性由 $R>2m$ 直接比较两项。所有不同块关于迹型正交，因为各块自对偶且互不同构。故 $\mathfrak h$ 必含 $L_2$。

## 3. 从第二块逐步升高

设已含 $L_j,L_2$，$2\le j<m$。取 $|I|=|J|=j,\ |P|=|Q|=2$，各组之间只有 $J\cap P=\{x\}$ 这一处交，所需 $2j+3\le R$。则
$$
         [X_{I,J},X_{P,Q}]
                =\pm X_{I\cup(P\setminus\{x\}),(J\setminus\{x\})\cup Q}.
$$
确实两份算子均由偶数个奇生成元组成，移项中的不收缩项相消。只有 $a_xc_x+c_xa_x=1$ 可留下一个收缩。右端非零且在 $L_{j+1}$。故一直上升到 $L_m$，完证。

特别地，一个被 $\rho(\operatorname{GL}(V))$ 固定的任意混合张量，若不为整个 $\operatorname{GL}(W)$ 固定，则其稳定子 Lie 代数必为 $d\rho(\mathfrak{gl}(V))$。这里也允许加入任意平凡位置并取直和。
