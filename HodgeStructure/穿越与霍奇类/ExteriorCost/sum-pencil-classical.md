# 两张任意秩幺幂系统的加法中卷积给完整经典群

设 [268](./sum-pencil-additive.md) 的两张非平凡不可约复局部系统在无穷处光滑，相遇值两两不同，并且在全部有限点的局部单值幺幂。仍只用一条平移轴，记其抛物一次为 $H$。**结论。** 其普通单值复 Zariski 闭包 $G$ 是

* 两张均自对偶且两个不变型同为对称或同为交替时，$\mathrm{Sp}(H)$；
* 两张均自对偶且不变型一对称一交替时，$\mathrm{SO}(H)$；
* 至少一张不自对偶时，$\mathrm{SL}(H)$。

所写的群均按原表示。使用 [269](./sum-pencil-press.md)–[270](./sum-pencil-return.md)，不限制原群的类型。下面补足由尺度像到全空间的线性步骤。

## 一　存在交秩至少二的两片

记 $K=\tau(V)\subset H,\ U=b^*(V^*)\subset H^*$。它们同维，$U(K)=0$，维数至少四，因为每张非平凡幺幂输入至少二维。取 $\mathfrak g_1,\mathfrak g_2$ 内各一枚非零半单元素。它们迹零，故在所给表示中秩各至少二。由 269(2)，有 $A\in\mathfrak g$ 使 $bA\tau$ 秩至少四。考察 $b\exp(tA)\tau$，常数项为零，故已有四阶子式首项非零。因此对一般 $g\in G$，
$$
                       \operatorname{rk}(U\times gK\to\mathbf C)\ge 4 .
\tag{1}
$$

## 二　自对偶

令 $B$ 为 $H$ 上的比较配对，其符号因曲线一次而与 $V$ 上的原乘积型相反。$N=\tau b$ 在李代数内，故 $\ker b=K^\perp$，特别 $K$ 全迷向，且 $U$ 对应 $K$。定义
$$
                  C(v,bh)=B(\tau v,h).
$$
良定义且非退化。由 269 第一节两侧在尺度像上的自然全作用，$C$ 是 $V$ 上的不变型，故为原乘积型的非零倍。于是 270 使 $\mathfrak g$ 含有 $K$ 内的全部双向张量，在 $B$ 交替时为 $\operatorname{Sym}^2K$，对称时为 $\bigwedge^2K$。具体地，$P$ 的自伴随等价于 $C(Pv,w)$ 具有 $C$ 的符号，而 $B(\tau P b z,h)=C(Pbz,bh)$。

交替时任取非零 $x\in K$，$x^2\in\mathfrak g$。由连通不可约性及 [249 第二节](./sum-pencil-rank.md) 的轨道法即得全辛群。

对称时按 (1) 取 $u,z\in K,\ v,y\in gK$，两组之间的交表是单位二阵。取 $K$ 内同时正交于 $v,y$ 的非零 $x$。现有 $x\wedge u$ 及 $v\wedge y$，由李括号得 $x\wedge y$，故有 $x\wedge(y+z)$。第二向量自交为二，且与 $x$ 正交。用 [257](./sum-pencil-orthogonal.md) 的非迷向情形得分块。因 $G$ 连通、不可约，只能一块，故为全特殊正交群。

## 三　非自对偶

此时 $\mathfrak g$ 含 $K\otimes U$。固定 $0\ne x\in K$，令
$$
         F_x=\{\beta\in H^*:x\otimes\beta\in\mathfrak g\}.
$$
因迹零，$F_x\subseteq x^\perp$。由 (1)，对一般 $g$ 有
$$
                        gU\cap x^\perp\subseteq F_x .
\tag{2}
$$
取 $u\in U$ 与 $v\in gK$ 配对非零，对 $\beta\in gU\cap x^\perp$，用 $x\otimes u$ 与 $v\otimes\beta$ 的括号即可。

若 $y\in H$ 被 $F_x$ 消去，因一般 $gU$ 不消去 $x$（由不可约性），按 (2) 有唯一数 $c_g$ 使 $\beta(y)=c_g\beta(x)$ 对一切 $\beta\in gU$ 成立。现取一般的 $g,h$。由 (1) 的平移，存在 $v\in hK$，使 $x,v$ 在 $gU$ 上给出的两个线性函数独立。取 $\eta\in hU$ 满足 $\eta(x)\ne0$。对 $g$ 左乘
$$
                \exp(t(v\otimes\eta))=1+t(v\otimes\eta),
$$
因 $\eta(v)=0$。这将 $gU$ 的向量改为 $\beta-t\beta(v)\eta$。在 $t$ 充分小时仍落在定义 $c$ 的开部。取 $\beta(v)=0,\beta(x)\ne0$，知新的比例仍是 $c_g$；再取 $\beta(v)\ne0$，得 $\eta(y)=c_g\eta(x)$，故 $c_h=c_g$。

于是一般 $gU$ 均消去同一个 $y-cx$，由稠密性和不可约性 $y=cx$。得 $F_x=x^\perp$。对 $Gx$ 上每枚向量结论同样成立，在此轨道里取一组基，则所有非对角矩阵单位都在 $\mathfrak g$，由括号补齐无迹对角阵。故 $G=\mathrm{SL}(H)$。
