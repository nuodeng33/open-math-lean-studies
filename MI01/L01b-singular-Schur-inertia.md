# L01b：奇异最坏点上的剩余交叉自由度、整列秩与惯性

**范围。** 沿用 [L01a](L01a-common-missing-space.md) 的未正则化下界严格全局极小点，$1<p<2$，$s=p/2$，压到两行聚合支持并设 $m\le n$。以下是经典必要条件，未 Lean。只在总支持内使用凹迹幂切平面，**不假设总 Gram 可逆**。

令 $Q=TT^*$，$\mathcal N=\ker Q=\{(x,Rx):x\in U\}$，$R:U\to V$ 是线性同构，$d=\dim\mathcal N=\dim U=\dim V<m$，$\mathcal H=\mathcal N^\perp$。这里 $d<m$ 由 L01a §4–5 给出；$d=0$ 时按空子空间理解。记 $Z=Q^{s-1}$ 在核上取零，$K=Z_{12}$，$K_0=\pi_{U^\perp}K|_{V^\perp}$，其中 $\pi$ 表示正交投影。

**结论。** $K_0$ 和 $K$ 分别有行秩 $m-d$ 和 $m$。每个正列 $\binom{A}{B}$ 的秩都是 $n$，存在唯一满行秩 $F$ 使 $A=FB$。正列的两个 Euler 系数 $\alpha,\beta>0$ 如 L01a §4，记

$$
P=AA^*,\quad D=BB^*,\quad X=\alpha P^{s-1},\quad Y=\beta D^{s-1},\quad L=Z_{11}-X.
$$

则 $L$ 恰有 $m-d$ 个正特征值、$d$ 个负特征值，没有零特征值。特别地，当 $Q$ 奇异时，不能把下面的 $L$ 当成正定矩阵铅笔。

## 1. 固定两条边际时可以改变哪一块

取一个正列，其 $P,D\succ0$ 由 L01a §2 保证。按 $U,U^\perp$ 分块写 $P$，按 $V,V^\perp$ 分块写 $D$。把 $\mathcal H$ 中的向量依次写为 $(x_1,x_0;y_1,y_0)$，其中 $x_1=-R^*y_1$。令

$$
E(v,u_0,v_0)=(-R^*v,u_0;v,v_0),
\qquad E: V\oplus U^\perp\oplus V^\perp\ \longrightarrow\ \mathcal H .
$$

$E$ 是线性同构，未必等距。具有给定边际 $P,D$ 且支持在 $\mathcal H$ 中的全部列 Gram，恰为

$$
G(C)=E
\begin{pmatrix}
D_{11}&M^*&N^*\\
M&P_{00}&C\\
N&C^*&D_{00}
\end{pmatrix}E^*,\qquad
M=-P_{01}R^{-1},\quad N=D_{01},
\tag{1}
$$

且中间矩阵需半正定。因为 $P_{11}=R^*D_{11}R$ 由原列已知，$P_{01}=-MR$、$D_{01}=N$，所余 $C:V^\perp\to U^\perp$ 是唯一可变块。反之，任一这样的半正定阵均能取平方根实现为新列，列宽自由。特别地 (1) **保持两个完整边际**，不是只保留两个块范数；所有变动只发生在完整 Gram 的 $U^\perp,V^\perp$ 交叉及其伴随。

去掉 $D_{11}\succ0$ 的 Schur 补条件等价于

$$
\begin{gathered}
P_0=P_{00}-M D_{11}^{-1}M^*\succ0,\qquad
D_0=D_{00}-N D_{11}^{-1}N^*\succ0,\\
C=M D_{11}^{-1}N^*+P_0^{1/2} W D_0^{1/2},\qquad
\|W\|_{\mathrm{op}}\le1 .
\end{gathered}\tag{2}
$$

这里 $P_0$ 是 $P_{11}$ 的通常 Schur 补，因为 $P_{11}=R^*D_{11}R$，$M=-P_{01}R^{-1}$；$D_0$ 同理。因此两者正定，交叉收缩参数化由对角块归一后对单位阵取 Schur 补得到。$d=0$ 时删除含 $D_{11}$ 的项，直接用 $P_0=P,D_0=D$。

## 2. 唯一切平面极小与整列秩

把原列换成任意 (1)，总 Gram 记为 $Q'$。分母不变，且 $Q'$ 仍支持在 $\mathcal H$。只在 $\mathcal H$ 上，$Q$ 正定；若 $Q'\ne Q$，严格凹性给出

$$
\operatorname{tr}(Q')^s<\operatorname{tr}Q^s+s\operatorname{tr} Z(Q'-Q).
$$

即便 $Q'$ 在此空间内奇异，该严格切平面界仍由从 $Q$ 出发的线段得到。由全局极小性，原选择必须是 $\operatorname{tr}ZQ'$ 的唯一极小者。依 (2)，其随 $W$ 变化的部分为

$$
2\operatorname{Re\,tr}(P_0^{1/2}K_0D_0^{1/2})^*W .
$$

若 $K_0$ 缺行秩，在其加权矩阵的左右正奇异空间正交补中各选一个单位方向。将正奇异对反对齐，再将所选零方向对取相反的两种符号，得到不同收缩、相同极小值，矛盾。故 $K_0$ 满行秩。最优 $W$ 逐一反对齐正奇异对，因较小侧正交基已用尽，$WW^*=I_{m-d}$。在 (1) 的 Schur 补中，归一化后的对角均为单位阵，交叉块为 $W$，所以该补的秩为 $n-d$。加回 $D_{11}$ 的秩 $d$ 得整列秩 $n$。

由于 $B$ 满行秩 $n$，故 $A=FB$，且 $F=AB^*(BB^*)^{-1}$ 唯一。$A$ 满行秩给出 $F$ 满行秩。这一步没有先固定原输入宽度。

## 3. 惯性与未压缩交叉秩

由原正列两槽 Euler 有 $LF=-K$、$Z_{22}-Y=-K^*F=F^*LF$。所以

$$
\mathcal M=Z-\operatorname{diag}(X,Y)
=\binom{I}{-F^*}L\begin{pmatrix}I&-F\end{pmatrix}. \tag{3}
$$

$\mathcal M$ 在 $\mathcal H$ 上的二次型非负：在这一个正列内添加新输入坐标 $\sqrt\delta\,(x,y)$，取任意 $(x,y)\in\mathcal H$，则 $Q$ 在固定支持上正定，两边际亦正定。对 $\operatorname{tr}Q^s-\lambda\operatorname{tr}S^s$ 的右导数是 $s\,(x,y)^*\mathcal M(x,y)$，必须非负。故 $L|_{U^\perp}$ 的压缩半正定。若其二次型在 $x\in U^\perp$ 上为零，正半定型的零方向与 $\mathcal H$ 内全部向量正交，特别与所有 $(0,y)$、$y\in V^\perp$ 配对为零。这给 $K_0^*x=0$，而 $K_0$ 满行秩，故 $x=0$。因此 $L$ 至少有 $m-d$ 个正特征值。

另一方面，$\mathcal M$ 的二次型在 $\mathcal N$ 上严格负定，因为 $Z$ 在此为零、$X,Y\succ0$。由 (3)，映射 $(x,y)\mapsto x-Fy$ 在 $\mathcal N$ 上必为单射，且像为 $L$ 的 $d$ 维严格负子空间。两种维数相加已达 $m$，故 $L$ 的惯性如前述。于是 $K=-LF$ 满行秩，每个正列的图为 $F=-L^{-1}K$。

对上签列，L01a 给出 $\operatorname{ran}B_\sigma=V^\perp$。若 $A_\sigma\ne0$，由该稿的 Euler 公式有 $A_\sigma=-L_\sigma^{-1} K B_\sigma$、$L_\sigma\succ0$。故 $\operatorname{rank} A_\sigma\ge\operatorname{rank} K_0=m-d$；又 $\operatorname{ran}A_\sigma\subseteq U^\perp$，所以等号成立。若 $A_\sigma=0$，只保留原来的下槽张成，不对零槽用普通 Euler。

## 4. 不能省略的条件

任意 PSD 收缩扰动未必保留 $\mathcal H$，因此先在 (1) 中消去核相容约束，再对剩余交叉作线性极值；不能直接在奇异 $Q$ 的环境空间使用 G05 或 L01 的严格切平面。这里没有证明所有正列图一致，也没有排除 $0<d<m$ 的全部情形。[精确小例](check_l01b.py) 仅检查 (1)–(3) 的有限维构造，不是原题反例。
