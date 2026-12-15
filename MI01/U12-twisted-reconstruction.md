# U12：单核 Euler 对角式的扭转消元

**范围与结论。** 在 [U11](U11-double-resonance.md) 相同的上界严格极值条件下，固定正的二阶压缩表 $C=(c_{ij})$、四个块的小大奇异值比 $r_{ij}$，交换列使 $\det C>0$。下述计算不需要猜酉基。若 [U08](U08-two-sided-positive-core.md) 的 $\Delta$ 是单谱，外 Gram 的全部对角元由两个可逆四阶线性系统给出；余下的四个行列式及四个形状约束对五个组合未知量是线性的，系数只依赖于**一个**正参数。另给出 $\Delta$ 重谱的正核约束。

只是经典必要条件和重建接口，不是 MI-01 证明；没有假定八行矩阵恒有列满秩或相容方程只有有限个解。尤其须另验由候选表实际计算出的非线性总 Gram 幂。

## 1. 规范及已知常数

取 U08 的实规范（由 U10 的单核论证去掉外部酉因子）。设
$$
T_{ij}=P_i D_{ij}U_j^T,\qquad
D_{11}=D_{21}=D_{22}=I,\quad D_{12}=\Delta=\operatorname{diag}(x_1,x_2).
$$
令 $M_i=P_i^TP_i,\ N_j=U_j^T U_j,\ \mu_i=\sqrt{\det M_i},\ \nu_j=\sqrt{\det N_j}$。允许所有 $P_i$ 同乘一个正数、$U_j$ 乘倒数，固定 $\mu_2=1$。相应有
$$
P_1^T (Z_L)_{12}P_2/\gamma=k I,\qquad
U_1^T (Z_R)_{12}U_2/\gamma=\operatorname{diag}(w_1,w_2),
\qquad k,w_1,w_2>0.
$$
记 $d_{ij}=|\det T_{ij}|=c_{ij}^2r_{ij}/(1+r_{ij}^p)^{2/p}$，则
$$
\mu_1=d_{11}/d_{21},\quad \nu_1=d_{21},\quad\nu_2=d_{22},\quad
\delta=x_1 x_2=\frac{d_{12}d_{21}}{d_{11}d_{22}}.
\tag{1}
$$

沿用 U11 的 $\ell=\begin{psmallmatrix}a&b\\c&d\end{psmallmatrix},\tau=\begin{psmallmatrix}A&B\\C_0&D\end{psmallmatrix}$ 及 U10 的 $\mathcal R$。由 U11，可固定一条实核向量 $(m_1,-m_2,n_1,-n_2)^T\ne0$，使实际归一化 Gram
$$
\widehat M_i=M_i/\mu_i=\begin{pmatrix}X_{i1}&\rho m_i\\\rho m_i&X_{i2}\end{pmatrix},
\qquad
\widehat N_j=N_j/\nu_j=\begin{pmatrix}Y_{j1}&\rho n_j\\\rho n_j&Y_{j2}\end{pmatrix}.
$$
此处 $m_i,n_j$ 是**固定的核坐标**，不再含实际公共尺度 $\rho>0$；可同时变号调整尺度符号。四个归一化 Gram 均行列式一，所有对角元为正。

## 2. 只改变一条边的四阶方程

设 $i'=3-i$ 也用于交换坐标，且 $h=1,2$。定义
$$
R(t)=
\begin{pmatrix}
 b-a&0&-A&-B/t\\
 0&c-d&-C_0&-D\\
 -A&-C_0&c-a&0\\
 -Bt&-D&0&b-d
\end{pmatrix},\qquad
z_h=(X_{1h},-X_{2h},-Y_{1h'},Y_{2h'})^T .
$$
则
$$
R(x_h/x_{h'})z_h
=k\begin{pmatrix}
 (x_h^{-1}-1)/\mu_1\\-(1-x_h)/\mu_2\\0\\0
\end{pmatrix}
+w_{h'}\begin{pmatrix}
 0\\0\\-(1-x_{h'})/\nu_1\\(x_{h'}^{-1}-1)/\nu_2
\end{pmatrix}.
\tag{2}
$$
为核对符号，在 U10 (4) 先除 $\gamma$，右乘块逆，作 $P_i$ 合同后再除 $\mu_i$。按 U10 (5)，右方为
$$
\ell_{ij}\widehat M_i-\tau_{ij}(\det D_{ij})D_{ij}^{-1}\widehat N_j^{-1}D_{ij}^{-1}.
$$
第 $h$ 个对角元为 $\ell_{ij}X_{ih}-\tau_{ij}(D_{ij,h'}/D_{ij,h})Y_{jh'}$。第一行取第 2 格减第 1 格，第二行也取第 2 格减第 1 格，给出 (2) 前两个坐标。对右 Gram 按 U10 的另一个合同，取 $h'$ 坐标并交换 $M,N$，第一列取第 1 格减第 2 格，第二列也取第 1 格减第 2 格，给出后两个坐标。

只有两条相反定向的四环置换对行列式的 $t$ 依赖不消掉。由 $R(1)=\mathcal R$ 奇异，
$$
\det R(t)=-A B C_0 D(t+t^{-1}-2).
\tag{3}
$$
故只要 $x_1\ne x_2$，(2) 两个系统均可逆；无须另假定 $\mathcal R$ 的任一指定子式非零。

## 3. 单谱支的线性重建

取 $x_1=x>\sqrt\delta,\ x_2=\delta/x$（可交换共同两轴）。令 $P,Q$ 为两个 $4\times2$ 实矩阵，分别由 (2) 的 $h=1,2$ 求解并将结果的第 2、3 项反号得到，即
$$
(X_{11},X_{21},Y_{12},Y_{22})^T=P(k,w_2)^T,\qquad
(X_{12},X_{22},Y_{11},Y_{21})^T=Q(k,w_1)^T.
$$
记 $P_i,Q_i$ 为此两矩阵的第 $i$ 行（仅本节重用字母）；$P_i\otimes Q_j$ 表示依次列出 $P_{i1}Q_{j1},P_{i1}Q_{j2},P_{i2}Q_{j1},P_{i2}Q_{j2}$。令
$$
u=(k^2,kw_1,kw_2,w_2w_1)^T,\qquad v=\rho^2,
\quad b_*=(m_1,m_2,n_1,n_2).
$$
四个归一化行列式给出
$$
(P_i\otimes Q_i)u-(b_*)_i^2 v=1,\qquad 1\le i\le4.
\tag{4}
$$
设 $e_{ij}=D_{ij,1}/D_{ij,2}$。因为
$\operatorname{tr}(M_i D_{ij} N_j D_{ij})/d_{ij}=r_{ij}+1/r_{ij}$，再有
$$
\left[e_{ij}(P_i\otimes Q_{j+2})+e_{ij}^{-1}(P_{j+2}\otimes Q_i)\right]u
  +2m_i n_j v=r_{ij}+r_{ij}^{-1},\qquad i,j\in\{1,2\}.
\tag{5}
$$
这些是五个未知量的八个线性方程。还须
$$
u_1u_4=u_2u_3,\quad u_\ell>0,\quad v>0,
$$
以及重建后的八个对角元正。给定满足这些约束的解，唯一恢复 $k=\sqrt{u_1},w_1=u_2/k,w_2=u_3/k,\rho=\sqrt v$。重建正定 Gram 后可取其正定平方根作为外因子。到这里只说明形状和差分约束满足；还须重新形成 $Z_L,Z_R$ 并验 U08 及**未相减**的完整 Euler 方程。即使它们全过也不把驻点当成全局最大。

给定 $C,r$ 后，系数都是 $x$ 的有理函数。在某个五阶子式非零的区间可消去五个线性未知量，用一元方程及不等式筛；若降秩，须保留线性解空间，不能直接除以零子式。排除严格极值仍须覆盖所有形状参数。

## 4. 重谱支的额外限制

若 $\Delta=\lambda I$，则 $\lambda<1$。实际上按 U10 §2，第二行格 $21$ 与 $22$ 对应的正定 Euler 边际之差，经合同为 $(1-\lambda)k I$。边际的 Schatten $s/(s-1)$ 范数分别为 $g_{21}>g_{22}$，故不可能 $\lambda\ge1$。

此时 $w_1\ne w_2$，否则 U08 的两侧交叉归一化与 $\Delta$ 都是标量，故可对四个实外 Gram 同时作任意正交旋转而保持这些条件。每次旋转后的四个非对角元（按 U10 的符号）仍在同一单核内。若固定一个非零的无迹 Gram 部分，则其余无迹部分皆与之成实比例：用恒等旋转和 $\pi/4$ 旋转分别取无迹对称阵的两个独立坐标即可。因此四个 Gram 同时正交对角化，排除严格违例。

现在 (2) 左乘实核向量的转置。因两次使用相同的 $\mathcal R$ 而 $w_1\ne w_2$，系数分别消失，给出
$$
\frac{m_1}{\lambda\mu_1}+\frac{m_2}{\mu_2}=0,\qquad
\frac{n_1}{\nu_1}+\frac{n_2}{\lambda\nu_2}=0.
\tag{6}
$$
$m_1,m_2$ 同时为零不可能，否则 $-A n_1+B n_2=0$ 与 (6) 迫全零；另一对同理。因此每对均严格异号。由 $\mathcal R$ 四行，四个对角元的符号均为 $m_1n_1$ 的符号。若均负，便有 $d>c$ 且 $g_{22}<g_{21}$，与 U11 §5 的 $I-\Delta$ 不定结论矛盾。故四者皆正。调整核的共同正负后，$(m_1,-m_2,n_1,-n_2)$ 逐项正。$\mathcal R$ 对角以外非正，故以这条正核向量作对角合同后是正边权的连通图 Laplacian，特别地 $\mathcal R\succeq0$。

重谱支尚未排除。这里的正核条件是重谱支的必要条件，不能倒推任何给定正核表都是这种严格极值。

