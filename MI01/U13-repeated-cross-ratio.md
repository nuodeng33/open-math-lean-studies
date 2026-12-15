# U13：四个二阶块的上界严格极值不可能有重交叉比

**结论。** 在 [U12](U12-twisted-reconstruction.md) 的同一条件下：$2<p<3$，上界严格违例的全局极大值，两个正混合列、支持压缩后四个块均是可逆的 $2\times2$ 矩阵。则 [U08](U08-two-sided-positive-core.md) 的正交叉比 $\Delta$ 的两个谱值**不同**。故 [U11](U11-double-resonance.md) 的单核实表只能落在 U12 §3 的单谱支。经典推导，未 Lean；没有排除该单谱支或更大尺寸的反例。

**思路。** 假设交叉比为标量。由总 Gram 的四谱插值和接触梯度的反对称部分，推出四个 $\tau$ 满足 $AD>BC_0$；由同一组 Euler 方程在二阶正定锥上导出相反的 $AD<BC_0$。以下不使用任何修改过的极值泛函。

## 1. 假设与四个正定点

沿用 U12 的实规范。为避免字母冲突，记
$$
T_{ij}=e_{ij}P_i U_j^T,\quad
(e_{ij})=\begin{pmatrix}1&\lambda\\1&1\end{pmatrix},
\qquad 0<\lambda<1,
$$
即反设 $\Delta=\lambda I$。外 Gram 为 $M_i=P_i^TP_i,N_j=U_j^TU_j$，$\mu_i=\sqrt{\det M_i},\nu_j=\sqrt{\det N_j}$；在实规范可直接取正定平方根为外因子。写
$$
X_i=M_i/\mu_i,\qquad Y_j=\nu_j N_j^{-1},
\quad K_0=kI,\quad J_0=\operatorname{adj}\operatorname{diag}(w_1,w_2).
$$
$X_i,Y_j$ 均为实对称正定、行列式一。U12 给 $k,w_1,w_2>0$ 且 $w_1\ne w_2$，故 $K_0,J_0$ 线性无关。

沿用
$$
(\ell_{ij})=\begin{pmatrix}a&b\\c&d\end{pmatrix},\quad
(\tau_{ij})=\begin{pmatrix}A&B\\C_0&D\end{pmatrix},\quad
u=b-a,\quad v=c-d,\quad w=c-a,\quad z=b-d.
$$
U12 §4 已给 $u,v,w,z>0$，且 $u+v=w+z$。将 U12 (2) 的两轴拼合（核方程补上非对角元），得
$$
\begin{aligned}
uX_1+A Y_1-BY_2&=(1-\lambda)r_1 K_0,\\
vX_2-C_0Y_1+DY_2&=(1-\lambda)r_2 K_0,\\
wY_1+A X_1-C_0 X_2&=(1-\lambda)t_1 J_0,\\
zY_2-B X_1+D X_2&=(1-\lambda)t_2 J_0,
\end{aligned}
\qquad
r=\binom{1/(\lambda\mu_1)}{1/\mu_2},\quad
t=\binom{1/\nu_1}{1/(\lambda\nu_2)} .
\tag{1}
$$
这里 $r_i,t_j$ 是本节定义的正权，不是奇异值比。记
$$
D_M=\operatorname{adj}(M_1^{-1}+\lambda M_2^{-1})=\lambda(r_1 X_1+r_2 X_2),\quad
D_N=\lambda N_1^{-1}+N_2^{-1}=\lambda(t_1 Y_1+t_2 Y_2).
\tag{2}
$$
二者都对角，由 U12 (6) 和二阶伴随映射的线性性得出。

## 2. 有效传递系数的符号

把 (1) 左侧写为实对称矩阵
$$
\mathcal L=
\begin{pmatrix}U&F\\ F^T&V\end{pmatrix},
\quad U=\operatorname{diag}(u,v),\quad V=\operatorname{diag}(w,z),\quad
F=\begin{pmatrix}A&-B\\-C_0&D\end{pmatrix}.
$$
它是 U10 的 $\mathcal R$ 以 $\operatorname{diag}(1,-1,-1,1)$ 所作的合同，因此半正定且恰有一维核。设核向量为 $(m,-m',-n,n')^T$，各 $m,m',n,n'>0$。由 U12 (6) 有
$$
r_1m=r_2m',\qquad t_1 n=t_2 n',\qquad
u m=A n+B n',\quad v m'=C_0 n+D n'.
\tag{3}
$$
于是 $R=(r,0)^T$ 与 $S_0=(0,t)^T$ 都在核正交补。取 $G$ 为 $\mathcal L$ 在该补空间上的逆并在核上置零，令
$$
\begin{pmatrix}\alpha&\beta\\ \beta&\chi\end{pmatrix}
=\begin{pmatrix}R^T\\S_0^T\end{pmatrix}G\begin{pmatrix}R&S_0\end{pmatrix}\succ0.
$$
对每个矩阵元应用 (1)，有
$$
\binom{D_M}{D_N}=\lambda(1-\lambda)
\begin{pmatrix}\alpha&\beta\\\beta&\chi\end{pmatrix}
\binom{K_0}{J_0}.
\tag{4}
$$
故 $D_M,D_N$ 亦线性无关。

还需要
$$
\operatorname{sgn}\beta=-\operatorname{sgn}(AD-BC_0).
\tag{5}
$$
确实，将 $G S_0$ 分成上下二向量 $\xi,\eta$，则 $U\xi+F\eta=0$，因此 $\beta=-r^TU^{-1}F\eta$。行向量 $r^TU^{-1}F$ 和 $t^T$ 都消去 $(n,-n')^T$，故前者是后者的标量倍。其第一项
$$
r_1 A/u-r_2 C_0/v
=r_1m\left(\frac{A}{An+Bn'}-\frac{C_0}{C_0n+Dn'}\right)
$$
的符号恰为 $AD-BC_0$ 的符号。由 $t^T\eta=\chi>0$ 即得 (5)。

## 3. 四谱插值强迫 $AD>BC_0$

置 $Q=TT^T\succ0$（因 $\lambda\ne1$），$s=p/2$，$G_T=\gamma^{-s}Q^{s-1} T$。U10 的 Euler 方程在每一格给出
$$
(G_T)_{ij}=\ell_{ij}T_{ij}-\tau_{ij}T_{ij}^{\sharp},\qquad
T_{ij}^{\sharp}=e_{ij}\mu_i\nu_j P_i^{-T}U_j^{-1}.
$$
此处取正行列式的实外因子，等式也可由 U11 §3 的 SVD 计算得到。对四阶正定 $Q$，有实数 $h,b_*,c_*,d_*$ 满足
$$
\gamma^{-s}Q^s=h Q-b_* \gamma^{-s}Q^{s-1}+c_* I-d_*Q^{-1},
\qquad b_*,d_*>0.
\tag{6}
$$
证明：在含全部谱值的四个不同正节点上，用幂指数 $-1,0,s-1,1$ 插值指数 $s$（不足四点时任补正节点）。严格递增正节点与严格递增实指数给出的广义 Vandermonde 行列式为正：非零性由先除去最低幂、再 Rolle 归纳得出；连续变形节点到 $1,q,q^2,q^3$、$q>1$ 时为普通 Vandermonde，判定正号。Cramer 法则中替换第 1、3 列后将新列移至最后分别需三次、一次换位，故两个系数为负。正归一化不改变符号。

设 $L_1=M_1 N_1 M_2,\ L_2=\lambda M_1 N_2 M_2$，并令 $\mathcal B=P_1^T(G_TT^T)_{12}P_2$。由 $G_T T^T=T G_T^T$ 的两种展开，
$$
\mathcal B=aL_1+bL_2-E M_2=cL_1+dL_2-H M_1,
\quad E=\mu_1(A\nu_1+\lambda B\nu_2)>0,\quad
H=\mu_2(C_0\nu_1+\lambda D\nu_2)>0.
\tag{7}
$$
另一方面，$P_1^TQ_{12}P_2=L_1+L_2$，从 $T^{-1}$ 的二阶核直接算得 $P_1^T(Q^{-1})_{12}P_2=-D_N/(1-\lambda)^2$。所以 (6) 化为
$$
\mathcal B=h(L_1+L_2)-b_* K_0+\frac{d_*}{(1-\lambda)^2}D_N .
\tag{8}
$$

记 $\operatorname{skew}(L)=L-L^T$。由 (7) 得 $w\operatorname{skew}L_1=z\operatorname{skew}L_2$，且两者不能同时为零。若为零，取实可逆 $W$ 使 $W^TM_1 W=I$、$W^TM_2W$ 对角。后者不是标量（由 U12 (6)，$M_1,M_2$ 的非对角元非零且异号）。此时 $W^TL_j W$ 对称迫 $W^{-1}N_j W^{-T}$ 与该单谱对角阵交换，故两者全对角。将 $P_i,U_j$ 换成 $P_i W,U_j W^{-T}$，因各 $e_{ij}$ 为标量，原表不变，而四个外 Gram 都对角；这与严格违例矛盾，见 U08 §3。

比较 (7)、(8) 的反对称部分，得 $h=(az+bw)/(w+z)$。再代 (7)，得
$$
\mathcal B-h(L_1+L_2)
=\frac{u}{u+v}(-wL_1+zL_2)-E M_2
=-\frac{v E M_2+u H M_1}{u+v}.
$$
因此 (8) 迫
$$
b_*K_0=\frac{v E M_2+u H M_1}{u+v}+\frac{d_*}{(1-\lambda)^2}D_N.
\tag{9}
$$
第一项是 $M_1,M_2$ 的正系数组合，且由 (9) 必为对角阵。因 $M_1,M_2$ 的非对角元非零且异号，产生对角阵的正系数组合只有一条射线，故该项为 $D_M$ 的正倍数。于是 $K_0$ 是 $D_M,D_N$ 的严格正系数组合。由 (4) 的逆矩阵第一行及两阵线性无关，得 $\beta<0$。由 (5)，
$$
AD>BC_0.
\tag{10}
$$

## 4. 正定锥里对角距离的支配

用实对称二阶矩阵上的 Lorentz 双线性型
$$
\langle X,Y\rangle=\tfrac12\operatorname{tr}(X\operatorname{adj}Y).
$$
它的平方型是 $\det X$；在坐标 $X=\begin{psmallmatrix}h+x&y\\y&h-x\end{psmallmatrix}$ 下即 $h^2-x^2-y^2$。对正定、行列式一的点，设 $d(X,Y)=\operatorname{arcosh}\langle X,Y\rangle$。内积至少为一，由 $X^{-1/2}YX^{-1/2}$ 两个互反的正谱值即得。所需距离事实可直接验证：

- $X$ 的 Lorentz 正交补负定。将 $Y,Z$ 分解为沿 $X$ 的分量与正交分量，对后者用 Cauchy，得
$$
|\langle X,Y\rangle\langle X,Z\rangle-\langle Y,Z\rangle|
\le\sinh d(X,Y)\sinh d(X,Z).
\tag{11}
$$
这也给三角不等式。
- 将 $X,Y$ 的正系数组合除以其行列式平方根得点 $Z$，则 $d(X,Z)+d(Z,Y)=d(X,Y)$。确实，在通过 $X,Y$ 的二维子空间内写 $Y=(\cosh t) X+(\sinh t)E$，$\langle E,E\rangle=-1$，$\langle E,X\rangle=0$，归一化后的 $Z$ 具有同形表示，参数在 $0,t$ 之间；重合点直接成立。

记 $q_{ij}=d(X_i,Y_j)$。由 $T_{ij}=e_{ij}P_iU_j^T$，
$$
2\cosh q_{ij}
=\operatorname{tr}(X_i Y_j^{-1})=r_{ij}+r_{ij}^{-1},
\qquad q_{ij}=-\log r_{ij}.
\tag{12}
$$
为简记，置 $R_i=(1-\lambda)r_i k>0$。由 (1) 前两条，矩阵
$$
I+(B/R_1)Y_2+(C_0/R_2)Y_1
$$
既是 $X_1,Y_1$ 的正系数组合，又是 $X_2,Y_2$ 的正系数组合。将它归一化为同一个点，然后对两条非对角距离用三角不等式，得到
$$
q_{11}+q_{22}\ge q_{12}+q_{21}.
\tag{13}
$$

还要证明
$$
\max(q_{11},q_{22})\ge\max(q_{12},q_{21}).
\tag{14}
$$
反设非对角最长，必要时交换两行和两列，令 $q_{12}$ 为最大值且 $q_{12}>0$。两条行方程在同时交换下仍有同样形式，只需相应重命名 $R_1,R_2$。定义线性泛函
$$
\Lambda(V)=\langle X_1,V\rangle\cosh q_{12}-\langle Y_2,V\rangle .
$$
则 $\Lambda(X_1)=0,\ \Lambda(Y_2)=\sinh^2 q_{12}>0$，且
$\Lambda(X_2)\ge\cosh q_{12}-\cosh q_{22}\ge0$。由 (1)
$$
(C_0 R_1+A R_2)I=C_0u X_1+A vX_2+(AD-BC_0)Y_2,
$$
故 (10) 给出 $\Lambda(I)>0$。

但 (1) 第一式及 (11) 给
$$
R_1\Lambda(I)=A\Lambda(Y_1)-B\Lambda(Y_2)
\le \sinh q_{12}\big(A\sinh q_{11}-B\sinh q_{12}\big)<0.
$$
最后一步由 $g_{12}>g_{11}$ 及 U10 (1) 的双曲表示
$$
\tau_{ij}=g_{ij}\,T_*(q_{ij}),\qquad
T_*(q)=\frac{\sinh((s-1)q)}{\sinh q\,(2\cosh(sq))^{(s-1)/s}} .
\tag{15}
$$
确实，$T_*(q)\sinh q$ 从零严格增加，正轴对数导数为 $(s-1)(\coth((s-1)q)-\tanh(sq))>0$。矛盾，(14) 得证。

## 5. 严格反向乘积

在 $q\ge0$ 上 $-\log T_*(q)$ 连续、递增且凸。正轴上，$\log T_*$ 的导数为
$$
(s-1)\coth((s-1)q)-\coth q-(s-1)\tanh(sq)<0;
$$
用 $0<s-1<1$ 和 $x\coth x$ 递增即可。其二阶导数为
$$
-(s-1)^2\operatorname{csch}^2((s-1)q)+\operatorname{csch}^2 q
-s(s-1)\operatorname{sech}^2(sq)<0,
$$
这里 $\sinh((s-1)q)<(s-1)\sinh q$。在零点取连续延拓。

故 (13)、(14) 推出 $T_*(q_{11})T_*(q_{22})\le T_*(q_{12})T_*(q_{21})$。这只用两项的初等凸性：先将两对各自降序，若较小对角项较小，就把非对角较小项的多余量转给其较大项，凸函数和不减，转移后较大项仍不超过较大对角项。由 (15) 和 U11 (1) 的 $g_{11}g_{22}<g_{12}g_{21}$，得到
$$
AD<BC_0,
$$
与 (10) 矛盾。重谱支排除完毕。没有把 $2\times2$ 的线性伴随映射、四谱插值或实 Lorentz 模型外推到其他块阶。

