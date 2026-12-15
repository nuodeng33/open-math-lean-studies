# G06：上界全局极值的公共核与单参数矩阵方程

**范围。** 固定两个有限维输出空间，列数和各列宽任意。沿用 [G04](G04-global-extremal-pencils.md)、[G05](G05-full-rectangular-dual-rank.md) 的非线性全局极大值，非固定尺寸局部驻点，也不是任意线性测试阵的极值。下文为经典推导，未 Lean。它限制假想反例的总 Gram 秩，不解决一般 MI-01。

令 $p=2s>2$，$t=s/(s-1)$，$\alpha=t-1=1/(s-1)$。删去零列并压到两行聚合支持，设其维数 $1\le m\le n$（必要时交换两行）。记

$$
Q_j=\begin{pmatrix}A_j&C_j\\ C_j^*&B_j\end{pmatrix}\succeq0,\quad
a_j^2=\|A_j\|_s,\quad b_j^2=\|B_j\|_s,\quad v_j=(a_j,b_j)^T,
\quad Q=\sum_jQ_j,\quad S=\sum_jv_jv_j^T.
$$

在 $\|S\|_s=1$ 下，$\gamma=\|Q\|_s$ 是所有允许表的最大值。写

$$
Z=\gamma^{1-s}Q^{s-1}=\begin{pmatrix}X&K\\K^*&Y\end{pmatrix},
\qquad H=\gamma S^{s-1}.
$$

称任意可行列 $(vv^T,R)$ 为**接触列**，若 $\operatorname{tr}ZR=v^THv$。这里 $v$ 由 $R$ 的两个对角块按上式定义，$R$ 在压缩后的行空间上。G04 证明所有实际列都接触，并且 $X,Y\succ0$。其正边际满秩论证只用了接触和公共上界，故也适用于未使用的接触列。

## 1. 秩结论及量词

若 $\gamma>1$，则必有 $S\succ0$ 和至少一列混合（$a_jb_j>0$）。确实，若 $S$ 秩一，则分解 $Q_j=F_jF_j^*$，按行写 $F_j=(F_{1j};F_{2j})$，有

$$
\|Q\|_s\le\sum_j\|F_{1j}^*F_{1j}+F_{2j}^*F_{2j}\|_s
\le\sum_j(a_j^2+b_j^2)=\operatorname{tr}S=\|S\|_s.
$$

若无混合列，则 $Q$ 块对角，逐行三角不等式给 $\|Q\|_s^s\le S_{11}^s+S_{22}^s=\|S\|_s^s$。

若实际列中有纯列（恰有一侧非零），必有 $Q\succ0$：例如纯第一行列的 $A_j\succ0$，故 $\ker Q\subseteq\ker Q_j$ 中的向量第一分量为零；第二分量则被 $Q_{22}\succ0$ 排除。若所有实际列都混合且存在两个不同的斜率 $r_j=b_j/a_j$，则下文证明

$$
\operatorname{rank} Q\ge n+1. \tag{1}
$$

因此每个 $\gamma>1$ 的全局极大值都满足 (1)，尤其 $m=1$ 时 $Q\succ0$。这里的 $m,n$ 必须是聚合支持维数；在补零空间不声称正定。$m>1$ 时 (1) 本身不排除奇异 $Q$。

## 2. 矩形极分解与核图

假设有混合实际列。由 G05，$K$ 满行秩。给定任一混合接触列，暂略下标，写 $A,B\succ0$。令

$$
W=A^{1/2}KB^{1/2},\qquad L=A^{-1/2}(WW^*)^{1/2}A^{-1/2}\succ0.
$$

$W$ 满行秩，唯一最优收缩为 $(WW^*)^{-1/2}W$，这是使 $\operatorname{Re\,tr}W^*U$ 最大者。由 G04 接触必须采用此收缩，故

$$
LAL=KBK^*,\qquad C=A^{1/2}(WW^*)^{-1/2}WB^{1/2}=L^{-1}KB.
$$

于是 $A=CB^{-1}C^*$，整个列 Gram 分解为

$$
R=\binom{L^{-1}K}{I_n} B\,\begin{pmatrix}K^*L^{-1}&I_n\end{pmatrix},
\qquad
\ker R=\{(Lu,-K^*u):u\in\mathbb C^m\}. \tag{2}
$$

若所有实际列都混合，因为 $K^*$ 单射，(2) 中的参数 $u$ 必须对所有列相同。记 $\mathcal D u=((L_j-L_1)u)_{j>1}$，即把这些差矩阵竖向叠放。由半正定性，

$$
\ker Q=\bigcap_j\ker Q_j=\{(L_1u,-K^*u):u\in\ker\mathcal D\},
\quad
\operatorname{rank}Q=n+\operatorname{rank}\mathcal D. \tag{3}
$$

这一定量恒等式不要求各 $L_j$ 交换。

## 3. 消去两个边际

记 $P=A/a^2,\ D=B/b^2,\ r=b/a$。G04 的 $G(P,V)$ 是方程 $U P U=V$ 的唯一半正定解：夹乘 $P^{1/2}$ 后取唯一半正定平方根即可，$V$ 可奇异。由 $LAL=KBK^*$ 以及 $(K^*L^{-1}K)B(K^*L^{-1}K)=K^*AK$，

$$
rG(P,KDK^*)=L,\qquad r^{-1}G(D,K^*PK)=K^*L^{-1}K.
$$

令 $h(r)=H_{11}+rH_{12},\ k(r)=H_{22}+H_{12}/r$。由 G04 (3)，

$$
A=a^2 h(r)^{-\alpha}(X+L)^\alpha,\qquad
B=b^2 k(r)^{-\alpha}(Y+K^*L^{-1}K)^\alpha. \tag{4}
$$

代入 $LAL=KBK^*$ 得到仅含一个正定未知矩阵的方程

$$
L(X+L)^\alpha L=\eta(r)K(Y+K^*L^{-1}K)^\alpha K^*,
\qquad
\eta(r)=r^2\left(\frac{h(r)}{k(r)}\right)^\alpha. \tag{5}
$$

$H$ 对角元为正、非对角元非负，所以 $\eta(r)$ 在 $r>0$ 上严格增加。等式右侧去掉 $\eta$ 后为正定矩阵，故不同斜率不可能给出相同 $L$。(3) 立即推出 (1)。

事实上给定 $\eta>0$，(5) 至多有一个正定解，并且解存在。考虑

$$
\Phi_\eta(L)=\operatorname{tr}(X+L)^t+\eta\operatorname{tr}(Y+K^*L^{-1}K)^t,\qquad L\succ0.
$$

第一项严格凸；第二项凸，因为逆映射在正定锥上算子凸（可用逆矩阵的 Schur 补表象），而迹幂在半正定锥上凸且对 Loewner 序递增。$\lambda_{\max}(L)$ 趋于无穷时第一项发散；$\lambda_{\min}(L)$ 趋于零时，$\|K^*L^{-1}K\|_{\mathrm{op}}\ge\lambda_{\min}(KK^*)/\lambda_{\min}(L)$，故第二项发散。唯一内点极小值的导数方程为

$$
0=(X+L)^\alpha-\eta L^{-1}K(Y+K^*L^{-1}K)^\alpha K^*L^{-1},
$$

即 (5)。这使 $L=L(\eta)$ 定义无歧义。反向不能把任意 $\eta$ 的解当成接触：还须核验 $\|X+L\|_t=h(r)$、$\|Y+K^*L^{-1}K\|_t=k(r)$ 及全局约束。

## 4. 未使用的接触列也受公共核限制

再假设 $1<s<2$ 且 $S\succ0$。记 $\Pi$ 为 $\ker Q$ 的正交投影。对任意接触列 $(vv^T,R)$，包括并未实际使用的列，有

$$
\ker Q\subseteq\ker R. \tag{6}
$$

证明：在 $\operatorname{supp}Q\oplus\ker Q$ 上对 $Q+\epsilon R$ 做 pinching，凸迹幂不增；在第一块再用切平面下界。因此对 $\epsilon>0$，

$$
\operatorname{tr}(Q+\epsilon R)^s
\ge\operatorname{tr}Q^s+s\epsilon\operatorname{tr}Q^{s-1}R+
\epsilon^s\operatorname{tr}(\Pi R\Pi)^s.
$$

另一方面，允许添加一列以及 $S\succ0$ 给出

$$
\operatorname{tr}(Q+\epsilon R)^s
\le\gamma^s\operatorname{tr}(S+\epsilon vv^T)^s
=\gamma^s+s\epsilon\gamma^s v^TS^{s-1}v+O(\epsilon^2).
$$

常数项和一阶项由归一化与接触抵消。因 $s<2$，得 $\Pi R\Pi=0$，又 $R\succeq0$，故 $R\Pi=0$。特别地，此时仅需存在一条纯轴接触即可推出 $Q\succ0$。若所有实际列都混合，任一额外混合接触的 $L$ 满足 $(L-L_1)\ker\mathcal D=0$，这是 (2)、(3)、(6) 和 $K^*$ 单射的直接推论。$s\ge2$ 时上述阶数比较不推出 (6)。

## 5. 先行边界与否证标准

- [Ma，24859002](https://doi.org/10.5281/zenodo.24859002) §§7–8 已有配对行轴、pinching 和两谱值结论，§11 有低指数三列归约。[Ma，24859135](https://doi.org/10.5281/zenodo.24859135) §§1–6 的两列归约只主张 $1<p\le3/2$，§7 式 (10) 已有正接触列的二阶支撑零向量和亏量关系。两稿记号与此处不同。不能把这些支撑、接触与少列思路本身当作新发现。
- 此处追踪的是**上半区非线性全局极值**的同一个 $K$ 如何约束所有列的公共核；上述推导不依赖两份稿件的区间计算。未对全部文献作排他性查重。
- 仍待查证：对出现于同一严格极值的不同斜率，能否排除 $(L_i-L_j)u=0$ 的非零解？不能从 $\eta$ 严格递增和各自极小值唯一，直接推出矩阵严格单调。若一般矩阵方程下的单调性失败，先检查 (4) 的范数、(6) 和 $Q=\gamma Z^\alpha$，不要把不满足接触条件的例子当作原题反例。即便排尽奇异极值，仍须处理正定极值和原题的低指数方向。
