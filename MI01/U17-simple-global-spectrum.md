# U17：可逆严格极值必须四谱互异

**结论。** 在 [U16](U16-four-node-projection.md) 的同一二阶块上界严格违例全局极值条件下，总矩阵 $T$ 的四个奇异值互异。连同 U13、U15，余下两混合列、真实行维 $2$ 的这种严格极值必须总矩阵可逆、四谱互异、交叉比单谱且没有特征值 $1$。以下是经典排除，未 Lean。不宣称已对任意输入或全部极值证明原题。

取 U12 实规范，沿用 U16 的 $\Theta_L,\Theta_R,G,M,\kappa$ 及 U14 的 $E_{ij}=G_{ij}T_{ij}^{-1}$、$\alpha_{ij},\beta_{ij}$。置 $t=\kappa+1=p/(p-2)$，仍有 $\operatorname{tr}\Theta_L^t=M=\gamma^{-t}<1$。假设 $\Theta_L$ 的不同谱值至多三个。$K=(\Theta_L)_{12}$ 与 $(\Theta_R)_{12}$ 均可逆，这是 U08 的交叉合同结论。

## 1. 可交换的行或列

若只有至多两个不同谱值，$\Theta_L^2$ 是 $\Theta_L,I$ 的线性组合，若有三个，则 $I,Q_L,GT^T$ 张成所有实谱函数（指数 $0,\kappa,\kappa+1$ 的广义 Vandermonde 可逆）。两种情况下 $I,Q_L,GT^T$ 都张成所有谱函数。

若一行两个局部左 Gram 交换，设为第一行，则 $(Q_L)_{11},(GT^T)_{11}$ 同时正交对角化，因为后者是同一批局部左 Gram 的谱函数之和。因此 $(\Theta_L)_{11},(\Theta_L^2)_{11}$ 在相同实基中也对角，于是 $KK^T$ 对角。选择另一行的基使 $K$ 成为正对角阵。

四阶 $\Theta_L$ 有一个重特征值 $\lambda$。在所选基中写
$$
\Theta_L-\lambda I=\begin{pmatrix}D&R\\R&B\end{pmatrix},
$$
其中 $D,R$ 对角，$R$ 可逆。其核在第一对坐标上的投影单射，故核恰为二维，任意 $v\in\mathbb R^2$ 都有 $(v,-R^{-1}Dv)$ 在核中。于是 $B R^{-1}D=R$，迫 $D$ 可逆、$B$ 对角。$\Theta_L$ 乃至 $Q_L$ 配对，按 [Ma 定理二](https://doi.org/10.5281/zenodo.24859002) 不可能严格违例。列方向同理应用于 $T^T$。

故每行局部左 Gram 不交换，每列右 Gram 不交换。特别地，四格奇异值各不重：$\alpha_{ij}>\beta_{ij}$。以下若不同谱值不足三个，可补正谱点到三个做插值；事实上两谱情形已由 $Q_L$ 与 $\Theta_L$ 的仿射关系和上述重谱论证排除，因为这时 $KK^T=(\Theta_L^2)_{11}-(\Theta_L)_{11}^2$ 与 $(\Theta_L)_{11}$ 自动交换。

## 2. 逆幂插值迫四格落在同一圆锥

取三个全局谱值 $0<x<y<z$；如 U15 §2，在其上以二次式 $P(u)=a_0(u^2-2Lu+L^2-D)$ 插值 $u^{-\kappa}$，其中 $a_0>0$。记 $F(u)=u^\kappa P(u)$。此时支撑投影为全单位阵，逐行有
$$
 I=\sum_j M c_{ij}^2g_{ij}^{-\kappa} F(E_{ij}).
\tag{1}
$$
由不交换，每一行的 $I,E_{i1},E_{i2}$ 线性无关。故 $F(E_{ij})$ 逐格标量：在 $\alpha,\beta$ 上 $F$ 的割线斜率为零。由 U15 §5 的二点差商式即
$$
(\ell_{ij}-L)^2-\tau_{ij}^2=D .
\tag{2}
$$
注意现在 $D$ 是插值常数，不是 U11 中的 $\tau_{22}$。

## 3. 非零 $D$ 迫二重核

记 $f_{ij}=\ell_{ij}-L$。U10 的非零实核向量 $(m_1,-m_2,n_1,-n_2)$ 等价于存在 $k_i,h_j$ 使
$$
k_i=f_{ij}m_i+\tau_{ij}n_j,\qquad
h_j=\tau_{ij}m_i+f_{ij}n_j .
\tag{3}
$$
若 $D\ne0$，在复数域取 $S^2=D$，令 $q_{ij}=(S-f_{ij})/\tau_{ij}\ne0$，则 $q_{ij}^{-1}=(-S-f_{ij})/\tau_{ij}$。由 (2)、(3)，
$$
k_i-Sm_i=-q_{ij}(h_j+S n_j),\qquad
k_i+Sm_i=-q_{ij}^{-1}(h_j-S n_j).
\tag{4}
$$
两组等式不可能所有左右端都为零，否则 $m_i,n_j$ 全零。任一非零组因 $q_{ij}\ne0$，两行及两列的相应坐标均不为零，从而 $(q_{ij})$ 有乘法分解 $q_{ij}=v_j/u_i$，其中 $u_i,v_j$ 均非零。

于是在 (3) 取 $m_i=u_i,\ n_j=v_j$，有 $k_i=Sm_i,\ h_j=-Sn_j$。改取 $m_i=u_i^{-1},\ n_j=v_j^{-1}$，有 $k_i=-Sm_i,\ h_j=Sn_j$。两条核向量不成比例，因为 $S\ne0$。这与 U11 的一维核矛盾（实矩阵的秩在复化时不变）。

## 4. 零 $D$ 时的共同方向与重根位置

因此 $D=0$。三根满足 $u^\kappa(u-L)^2=1/a_0$，必有
$$
0<x< y_0=\kappa L/(\kappa+2)<y<L<z,\qquad L>0 ,
\tag{5}
$$
由导数排序即得。写 $\epsilon_{ij}=f_{ij}/\tau_{ij}\in\{1,-1\}$，由 (3) 得 $k_i=\epsilon_{ij}h_j$。若这些 $k_i,h_j$ 中有一个非零，则 $\epsilon_{ij}$ 是一张可乘分解的符号表；若全零，则 $n_j=-\epsilon_{ij}m_i$，非零核同样迫符号表可乘分解。故总可选取非零的 $m_i,n_j$ 满足后一个等式，它们在 (3) 中给出 $k_i=h_j=0$。由 U11 的核唯一性，**实际** $m_i,n_j$ 也都非零且有 $k_i=h_j=0$。

每格的 $\alpha+\beta=2\ell-\tau(r+r^{-1})<2L$，因为形状比 $0<r<1$。由 U11 (3) 的严格切线，结合 (2) 的直线式 $\ell^2-\tau^2=2L\ell-L^2$，得每个非对角 $\ell$ 严格大于两对角 $\ell$。

置 $A=G-LT$。总矩阵满足 $AA^T=c I,\ c=1/(M a_0)>0$，而在原实规范中
$$
 A_{ij}=\tau_{ij}(\epsilon_{ij} T_{ij}-T_{ij}^{\sharp}) .
\tag{6}
$$
因此每个 $A_{ij}$ 都是非零正交倍数（在正行列式 SVD 上直接算）。且
$\operatorname{sgn}\operatorname{tr}(A_{ij}T_{ij}^T)=\epsilon_{ij}$，由 $\|T_{ij}\|_2^2>2\det T_{ij}$。分别变换两行两列的实正交基，可设
$$
 A=\begin{pmatrix}aI&bI\\ bI&-aI\end{pmatrix},\qquad a,b>0.
\tag{7}
$$
先把左上、右上、左下三个块消去正交因子；各行列的平方和与两行正交性确定余下系数。后面保留 (6) 的迹和行列式符号后果，不要求变基后的 $\sharp$ 仍保持原式。$T_{ij}$ 现在都对称，因为 $T_{ij} A_{ij}^T$ 对称。

若 $\epsilon_{ij}$ 正负混合，由可乘分解，正号恰有两个；由 $\ell$ 的严格排序，正号恰是两非对角格。因此 $\operatorname{tr}T_{11}<0<\operatorname{tr}T_{22}$，而 $\operatorname{tr}T_{12},\operatorname{tr}T_{21}>0$。这与 $T A^T$ 对称给出的
$$
 b(T_{11}-T_{22})=a(T_{12}+T_{21})
$$
取迹冲突。故四格符号相同。

在 (7) 的基下仍记外因子为 $P_i,U_j$；它们只是被左乘正交阵，外 Gram 不变。由 (3) 的 $h_j=0$ 与 U10 §3 的右侧合同，$U_j^T(T_{ij}^{-1}A_{ij})U_j$ 对角，等价于 $P_i^{-1}A_{ij}U_j$ 对角。用 (7)，每个 $P_i^{-1}U_j$ 均对角。因此存在同一可逆 $W=(v_1,v_2)$，使所有 $P_i,U_j$ 都是 $W$ 乘可逆对角阵；$v_1^Tv_2\ne0$，因 $m_i\ne0$。这使每块 $T_{ij}$ 都在 $v_1v_1^T,v_2v_2^T$ 的线性张成中。

原规范中 $\operatorname{sgn}\det A_{ij}=-\epsilon_{ij}$，四格相同，而原 $\det T_{ij}>0$。在 (7) 基下四个 $\det T_{ij}$ 的符号也相同，因为各格 $T_{ij},A_{ij}$ 经受相同的行列变换。故 $\det P_1,\det P_2$ 同号，合同 $P_1^T K P_2=kI$ 表明 $K$ 是正定或负定对称阵：写 $P_i=W\operatorname{diag}(p_{i1},p_{i2})$，则 $W^TKW$ 对角元为 $k/(p_{1h}p_{2h})$，两者同号。

考察
$$
 H=T A^T=c(\Theta_L-LI)^{-1}=R_1\otimes v_1v_1^T+R_2\otimes v_2v_2^T
$$
其中 $R_1,R_2$ 为实对称二阶阵。设 $\lambda\ne0$ 为 $H$ 的重谱值。将 $H-\lambda I$ 按 $I\otimes W^{-T}$ 作合同后重排坐标，得到
$$
\begin{pmatrix}
 R_1-\lambda q_{11}I&-\lambda q_{12}I\\
 -\lambda q_{12}I&R_2-\lambda q_{22}I
\end{pmatrix},\qquad
(q_{ij})=W^{-1}W^{-T},\quad q_{12}\ne0 .
$$
用第 1 节相同的核投影计算，两个对角块互为非零常数倍的逆，故 $R_1,R_2$ 交换。于是经同一块行指标的正交变换 $O$，$H$ 分解成两个二阶阵 $H_1,H_2$；各是 $v_h v_h^T$ 的线性组合，不是标量阵（两方向不正交，零阵又与可逆性冲突）。重谱值因此分别在两者中出现。

在同一分解下 $\Theta_L$ 的两个二阶阵 $\Theta_i'=L I+c H_i^{-1}$ 也共享重谱值，而 $K$ 是 $\Theta_1'-\Theta_2'$ 的标量倍数。因为 $K$ 正定或负定，重谱值既不能是全局最小 $x$，也不能是全局最大 $z$；正定差迫两端特征值严格排序。故只能是中间根 $y$。

## 5. 质量矛盾

先说明 $\max(g_{12},g_{21})>1$。写 $C=U\operatorname{diag}(\sigma,\rho\sigma)V^T$，其中 $0<\rho<1,\ \sigma=(1+\rho^p)^{-1/p}$，$U,V$ 都是第一列严格正的二阶旋转阵，来自正矩阵的首奇异向量及 $\det C>0$。两非对角元的第二模态相对第一模态都是负项，绝对比值 $q_1,q_2$ 在 $(0,1)$ 且乘积为 $\rho^2$。取 $q_i\ge\rho$ 的那格，有
$$
g_{ij}=\sigma^{p-2}\frac{1-\rho^{p-2}q_i}{1-q_i}
\ge \frac{1-\rho^{p-1}}{(1-\rho)(1+\rho^p)^{(p-2)/p}}>1.
$$
最后用 $1-\rho^{p-2}\ge(p-2)(1-\rho)$ 及 $(1+\rho^p)^{(p-2)/p}\le1+(p-2)\rho^p/p$。U11 §1 给 $\ell-\tau\ge 2^{-1/t}g$。由 (2) 的零 $D$ 情形，$L$ 等于 $\ell-\tau$ 或 $\ell+\tau$，故 $L^t>1/2$。

现在证明
$$
 z^t+2y^t>2L^t.
\tag{8}
$$
先固定 $L$，让 $y$ 从 (5) 的 $y_0$ 增至 $L$，取 $z>L$ 使 $y^\kappa(L-y)^2=z^\kappa(z-L)^2$；$z$ 随之递减。设 $r=(y/z)^{\kappa/2}$，则 $L=(z+ry)/(1+r)$。有
$$
 \frac{L}{(z^t+y^t)^{1/t}}=
 \frac{1+r^{p-1}}{(1+r)(1+r^p)^{1/t}},
$$
即 U11 §1 的 $l(r)-t(r)$，随 $r$ 递减。因此左边 (8) 在 $y=y_0$ 取最小。

归一化 $L=1$，记 $\delta=1/t\in(0,1/3)$，$B=z(y_0)^t$，
$$
 A_0=y_0^t=\left(\frac{1-\delta}{1+\delta}\right)^{1/\delta}\ge1/8 .
$$
$A_0$ 递减可从 $\operatorname{arctanh}\delta/\delta$ 的正幂级数看出。由转折点的极大性，取 $a_*=(3/5)^4$，有
$$
 \sqrt B\sinh(\delta\log B/2)=
 \max_{0<a<1}\sqrt a\sinh(-\delta\log a/2)
 \ge\sqrt {a_*}\sinh(-\delta\log a_*/2).
$$
以下两组有理数界均严格。对每个测试值 $b>1$，有 $-\log a_*>\log b$，因此 $\sinh(-\delta\log a_*/2)/\sinh(\delta\log b/2)$ 随 $\delta$ 递增（用 $x\coth x$ 递增）。

- 若 $\delta\le1/4$，则 $A_0\ge a_*$，且 $B>1741/1000$。后者只须在 $\delta\downarrow0$ 比较 $\sqrt b\log b<-\sqrt {a_*}\log a_*$，其中 $b=1741/1000$。确实 $\sqrt b<33/25,\ \log b<111/200$（指数四阶截断已足够），而 $\log(5/3)>51/100$ 由 $2\operatorname{arctanh}(1/4)$ 前两项给出。于是 $B+2A_0>1741/1000+2(3/5)^4>2$。
- 若 $\delta\ge1/4$，则 $B>7/4$。只须在 $\delta=1/4$ 比较，此时令 $b=7/4$，平方后为 $b^{3/4}(b^{1/4}-1)^2<(3/5)^3(2/5)^2$；用 $b^{1/4}<5751/5000$ 即可。于是 $B+2A_0>7/4+2/8=2$。

这就证明 (8)。但总质量 $M=x^t+2y^t+z^t>2L^t>1$，与严格违例要求的 $M<1$ 冲突。重谱分支排除。
