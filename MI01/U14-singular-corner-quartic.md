# U14：奇异单谱支的局部四次式、严格交错与根位

**结论范围。** 在 [U13](U13-repeated-cross-ratio.md) 同一上界全局严格违例极值条件下，$2<p<3$、两个正混合列、四个可逆二阶块、正压缩表 $C$ 满足 $\det C>0,\ \|C\|_p=1$。本篇**额外假设总矩阵 $T$ 奇异**。证明仅用 $C$ 和四个块奇异值比即可决定总 Euler 算子的三个正谱值，并给出若干必要不等式及矩等式。经典必要条件，未 Lean；不把余下标量条件的可行性当作反例，更未排除一般单谱支。

## 1. 奇异性、边际和弱交错

取 [U12](U12-twisted-reconstruction.md) 实规范 $T_{ij}=P_i D_{ij} U_j^T$，$P_i,U_j$ 取正行列式。除 $D_{12}=\Delta$ 外其余 $D_{ij}=I$。由 [U08](U08-two-sided-positive-core.md) 及 U13，可重排两轴使
$$
\Delta=\operatorname{diag}(1,\lambda),\qquad
\lambda=\frac{\det T_{12}\det T_{21}}{\det T_{11}\det T_{22}}>0,\qquad
\lambda\ne1.
$$
此时 $\operatorname{rank}T=3$。沿用 $s=p/2,\ \gamma=\|TT^T\|_s>1$，记
$$
\kappa=1/(s-1),\quad t=\kappa+1,\quad
\Theta_L=\gamma^{-s}(TT^T)^{s-1},\quad
\Theta_R=\gamma^{-s}(T^TT)^{s-1},\quad G=\Theta_L T=T\Theta_R .
$$
采用 [U10](U10-resonance.md) 的 $c_{ij},g_{ij},r_{ij},\ell_{ij},\tau_{ij},m_i,n_j$；这里 $m_i,n_j$ 是实际归一化外 Gram 的非对角元，含 U12 的公共尺度。按 [U11](U11-double-resonance.md) §3，$G_{ij}=\ell_{ij}T_{ij}-\tau_{ij}T_{ij}^\sharp$，正定矩阵 $E^L_{ij}=G_{ij}T_{ij}^{-1},\ E^R_{ij}=T_{ij}^{-1}G_{ij}$ 共谱
$$
\alpha_{ij}=\frac{g_{ij}}{(1+r_{ij}^p)^{1/t}},\quad
\beta_{ij}=\alpha_{ij}r_{ij}^{p-2},\qquad
p_{ij}(x)=(x-\alpha_{ij})(x-\beta_{ij}).
$$
写 $\mathcal D=\{11,22\},\ \mathcal O=\{12,21\}$，下标集合表示只取相应两格。U11 (1) 有 $\min_{\mathcal O}g>\max_{\mathcal D}g$。

U12 的交叉合同常量记为 $k>0,\ W=\operatorname{diag}(w_1,w_2)\succ0$。由 U10 §2，
$$
\begin{aligned}
P_1^T(E^L_{12}-E^L_{11})P_1&=k(\Delta^{-1}-I),&
P_2^T(E^L_{21}-E^L_{22})P_2&=k(I-\Delta),\\
U_1^T(E^R_{21}-E^R_{11})U_1&=W(I-\Delta),&
U_2^T(E^R_{12}-E^R_{22})U_2&=W(\Delta^{-1}-I).
\end{aligned}
\tag{1}
$$
由于 $\|E^{L,R}_{ij}\|_t=g_{ij}$，必有 $0<\lambda<1$。故每一差都是正半定秩一，四对谱均弱交错：对任意 $d\in\mathcal D,o\in\mathcal O$，
$$
\beta_d\le\beta_o\le\alpha_d\le\alpha_o.
\tag{2}
$$
写 $\ell=\begin{psmallmatrix}a&b\\c&d\end{psmallmatrix},\ \tau=\begin{psmallmatrix}A&B\\ C_0&D\end{psmallmatrix}$，则 $u=b-a,\ v=c-d,\ w=c-a,\ z=b-d$ 皆严格正。理由是
$\ell=(\alpha^{\kappa+1}-\beta^{\kappa+1})/(\alpha^\kappa-\beta^\kappa)$ 为区间 $[\beta,\alpha]$ 上以 $x^{\kappa-1}$ 加权的均值乘 $(\kappa+1)/\kappa$，重节点取极限；它随任一端点严格递增，且 (2) 的两端谱不可能都不增加。

## 2. 共享首行、首列及乘积不等式

取逐行逐列的特殊正交基，把 $P_i,U_j$ 化成下三角正对角。于是存在正数 $L_i,R_j,\xi_i,\eta_j$ 使
$$
P_i=L_i\begin{pmatrix}1&0\\m_i&\xi_i\end{pmatrix},\quad
U_j=R_j\begin{pmatrix}1&0\\n_j&\eta_j\end{pmatrix},\quad
\frac{T_{ij}}{L_iR_j}=\begin{pmatrix}1&n_j\\m_i&m_i n_j+d_{ij}\end{pmatrix},
\quad d_{ij}=\xi_i\eta_j\lambda^{[ij=12]}.
$$
这里 $d_{ij}$ 为**除去** $L_i^2R_j^2$ 的行列式，不是 U12 的未归一化行列式；仍有 $d_{12}d_{21}/(d_{11}d_{22})=\lambda$。总矩阵的左、右核各在两个第一轴组成的平面里，分别正交于 $(L_1,L_2)$ 和 $(R_1,R_2)$。$G$ 有完全相同的核，因此
$$
\frac{G_{ij}}{L_iR_j}=\begin{pmatrix}Z&h_j\\k_i&v_{ij}\end{pmatrix},
\quad
Z=\ell_{ij}-\tau_{ij}(m_i n_j+d_{ij}),\quad
k_i=\ell_{ij}m_i+\tau_{ij}n_j,\quad
h_j=\ell_{ij}n_j+\tau_{ij}m_i.
\tag{3}
$$
尤其
$$
K_{ij}:=\tau_{ij}d_{ij}
=(1+m_i^2)\ell_{ij}-Z-m_i k_i
=(1+n_j^2)\ell_{ij}-Z-n_j h_j.
$$
每一非对角 $K$ 都严格大于两对角 $K$。故
$$
AD<\lambda B C_0< B C_0.
\tag{4}
$$
再置 $J_i=k_i-Zm_i,\ H_j=h_j-Zn_j$，由 (3) 和局部铅笔行列式得
$$
J_i=\tau_{ij}\big(m_i d_{ij}+(1+m_i^2)n_j\big),\quad
H_j=\tau_{ij}\big(n_j d_{ij}+(1+n_j^2)m_i\big),\qquad
p_{ij}(Z)=-J_iH_j/d_{ij}.
\tag{5}
$$

## 3. 不用外 Gram 的四次式

设 $\theta_1,\theta_2,\theta_3>0$ 是 $\Theta_L$ 的三个正谱值，计重。则
$$
\boxed{\,p_{11}(x)p_{22}(x)-\lambda p_{12}(x)p_{21}(x)
=(1-\lambda)(x-Z)\prod_{l=1}^3(x-\theta_l)\,.}
\tag{6}
$$
确实，在左右核的正交补上，第一基向量分别取 $(L_1,L_2)/L,\ (R_1,R_2)/R$（$L,R$ 为相应欧氏长度），其余两基向量取原来的两个第二轴。记所得三阶矩阵为 $\widetilde T,\widetilde G$。铅笔 $x\widetilde T-\widetilde G$ 的首元为 $LR(x-Z)$；含第一行及第一列、其余索引为 $i,j$ 的二阶子式为 $LR L_iR_j d_{ij} p_{ij}(x)$。由三阶行列式的 Schur 补恒等式，这四个子式排成的二阶行列式等于首元乘三阶行列式（多项式恒等式，不要求首元非零）。又有
$$
\det\widetilde T=LR L_1L_2R_1R_2(d_{11}d_{22}-d_{12}d_{21}),\qquad
\det(x\widetilde T-\widetilde G)=\det\widetilde T\prod_l(x-\theta_l).
$$
约去正系数即得 (6)。

按递增次序记四根为 $q_1,\dots,q_4$。由 (2)，
$$
\begin{aligned}
q_1&\le\min_{\mathcal D}\beta,&
\max_{\mathcal D}\beta&\le q_2\le\min_{\mathcal O}\beta,\\
\max_{\mathcal O}\beta&\le q_3\le\min_{\mathcal D}\alpha,&
\max_{\mathcal D}\alpha&\le q_4\le\min_{\mathcal O}\alpha.
\end{aligned}
\tag{7}
$$
当 (2) 严格时，在四组节点 $\beta_{\mathcal D},\beta_{\mathcal O},\alpha_{\mathcal D},\alpha_{\mathcal O}$ 上左方四次式的符号依次为负、正、负、正；首项系数正，每一开区间恰有一根。弱情形可将四组节点分别加 $\epsilon,2\epsilon,3\epsilon,4\epsilon$ 后取极限。这一步不声称变动后的数据仍是极值。

## 4. 判定应删去哪一根

U10 (3) 给出非零核向量 $(m_1,-m_2,n_1,-n_2)^T$。由于 $u,v,w,z>0$，正对角缩放后核方程为
$$
x=Fy,\quad y=F^Tx,\qquad
F=\operatorname{diag}(u,v)^{-1/2}\tau\operatorname{diag}(w,z)^{-1/2},
$$
其中 $x=\operatorname{diag}(u,v)^{1/2}(m_1,-m_2)^T$，$y=\operatorname{diag}(w,z)^{1/2}(n_1,-n_2)^T$。$F$ 逐项正且 $\det F<0$。两个正交奇异方向均无零坐标：较大的左右向量同时逐项正，较小的左右向量各自异号，且二者第一坐标异号（取较大向量的定向正交补，使用 $\det F<0$）。因此除去共同变号只有以下两类。

### 情形 I：$m_1,-m_2,n_1,-n_2$ 皆正

由 (5)，$J_i,H_i$ 都与 $m_i,n_i$ 同号。因此 $p_{\mathcal D}(Z)<0,\ p_{\mathcal O}(Z)>0$，(7) 迫 $Z=q_2$。

### 情形 II：$m_1,m_2>0,\ n_1,n_2<0$

置 $s_i=k_i/m_i,\ t_j=h_j/n_j$，故 $s_i,t_j<\ell_{ij}$。逐格略去指标，写 $\sigma=\alpha+\beta=2\ell-\tau(r+r^{-1})$，$B_*=\ell^2-\tau^2$。由 (3) 有
$$
B_*=(s_i+t_j)\ell-s_i t_j,\qquad
s_i+t_j-\sigma=\frac{(s_i-Z)(t_j-Z)}{\tau d_{ij}} .
\tag{8}
$$
后一式也可直接展开，使用
$r+r^{-1}=(1+m_i^2)(1+n_j^2)/d_{ij}+2m_i n_j+d_{ij}$。于是 $s_i+t_j-\sigma$ 与 $p_{ij}(Z)$ 同号，包括同时为零。又因 $p_{ij}(x)=x^2-\sigma x+\ell\sigma-B_*$，
$$
p_{ij}(s_i)=(s_i+t_j-\sigma)(s_i-\ell),\qquad
p_{ij}(t_j)=(s_i+t_j-\sigma)(t_j-\ell).
\tag{9}
$$

若某一对角格 $ii$ 有 $p_{ii}(Z)\le0$，就有 $t_{3-i}>t_i$ 且 $s_{3-i}>s_i$。以第一式为例，[U11](U11-double-resonance.md) (3) 的严格切线性质给
$$
0<B_{*,i,3-i}-B_{*,ii}-\sigma_{ii}(\ell_{i,3-i}-\ell_{ii})
=(s_i+t_i-\sigma_{ii})(\ell_{i,3-i}-\ell_{ii})
 +(t_{3-i}-t_i)(\ell_{i,3-i}-s_i).
$$
第一项非正，最后括号严格正；列方向同理。因此两对角格不可能同时 $p_{ii}(Z)\le0$，排除 $Z=q_2,q_3$。

若 $Z=q_4$，则 $p_{\mathcal D}(Z)\ge0,\ p_{\mathcal O}(Z)\le0$。由 (9)，$s_i,t_i\in[\beta_{ii},\alpha_{ii}]$，故全都不超过 $Z$。于是 (5) 迫 $p_{\mathcal O}(Z)\ge0$，两个都为零。由 (6) 有某一 $p_{ii}(Z)=0$，即 $s_i$ 或 $t_i$ 等于 $Z$，上段的严格增加给出矛盾。

故 $Z=q_1$。此时所有 $p_{ij}(Z)\ge0$。若有 $p_{ii}(Z)=0$，则 $s_i$ 或 $t_i$ 等于 $Z$；由相邻非对角格的 (9)，$Z\ge\min_{\mathcal O}\beta\ge\max_{\mathcal D}\beta$。结合 $Z\le\min_{\mathcal D}\beta$，两对角格同时为零，又矛盾。因此 $Z<\min_{\mathcal D}\beta$，所有 $p_{ij}(Z)>0$。

### 共同的严格性

两类都已证明四个 $J_i,H_j$ 均不为零。故 (2) 其实处处严格。例如第一行的秩一差以 $(1,m_1)^T$ 为核向量，但 $E^L_{1j}(1,m_1)^T=(Z,k_1)^T$ 不与它平行，因为 $J_1\ne0$。在以核向量为首轴的正交基中，两格的非对角元相同且非零，仅第二对角元严格增加，因此两谱严格交错。第二行及两列同理。故 (7) 的每一有限端点均严格，四根互异。

## 5. 独立的幂矩复核

由 (6) 删去上节确定的 $Z$，剩余三根须均正；它们的次序不重要。令 $M=\sum_l\theta_l^t$。必有
$$
M=\gamma^{-t}<1,\qquad
\frac{1}{M}\sum_l\theta_l^{\kappa+h}
=\sum_{ij} c_{ij}^2 g_{ij}^{-\kappa}
 \big(\alpha_{ij}^{\kappa+h}+\beta_{ij}^{\kappa+h}\big),
\qquad h=0,1,2 .
\tag{10}
$$
确实，$\theta_l=\gamma^{-s}\sigma_l(T)^{p-2}$，且 $\sum_l\sigma_l(T)^p=\gamma^s$。故 $\sigma_l(T)^2=\theta_l^\kappa/M$；局部对应平方奇异值为 $c_{ij}^2g_{ij}^{-\kappa}$ 乘 $\alpha_{ij}^\kappa,\beta_{ij}^\kappa$。分别计算 $\|T\|_2^2,\ \operatorname{tr}(G^TT),\ \|G\|_2^2$ 即得，$h=1$ 是归一化核对。未声称这些矩条件单独充分。

另一个无需算根的符号核对：以 $\delta_C=(c_{12}c_{21}/(c_{11}c_{22}))^2$，则
$$
\operatorname{sgn}Z
=\operatorname{sgn}\left(1-
\left(\frac{g_{12}g_{21}}{g_{11}g_{22}}\right)^2
\frac{\lambda^{p-1}}{\delta_C^{p-2}}\right).
$$
由 (6) 常数项和 $\alpha_{ij}\beta_{ij}=g_{ij}^2(\det T_{ij}/c_{ij}^2)^{p-2}$ 即得。情形 I 必须 $Z>0$，情形 II 暂不预设 $Z$ 的符号。
