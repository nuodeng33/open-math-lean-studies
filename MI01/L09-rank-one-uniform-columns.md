# L09：任意列数的正秩一表开邻域，不要求列质量下限

**定理。** 固定 $2<q\le3$ 和 $\kappa>0$。取任意有限 $n$，正单位向量 $u\in\mathbb R^2,\ v\in\mathbb R^n$（欧氏范数），其中 $u_i\ge\kappa$。设实标量表 $V$ 满足
$$
        |V_{ij}-u_i v_j|\le \epsilon u_i v_j .
$$
存在只依赖 $q,\kappa$ 的 $\epsilon_*>0$，使 $0\le\epsilon\le\epsilon_*$ 时，写
$$
 F(T)=\operatorname{tr}|T|^q,\quad J_q(V)=(VV^*)^{q/2-1}V,
 \qquad \Lambda_{ij}=J_q(V)_{ij}/V_{ij}^{q-1},
$$
则 $\Lambda_{ij}>0$，且对任意相容复矩形两行 $n$ 列块阵 $T$ 有
$$
 \boxed{\qquad
 F(T)\le\sum_{i,j}\Lambda_{ij} F(T_{ij}).
 \qquad}\tag{1}
$$
取等恰在补零、各块行与列独立酉变换后 $T=V\otimes W$ 时发生。**无维数、无列数、无最小奇异值、无最小正列质量的限制**；有零列时先删去，结论针对实际非零列。近秩一的是定义权的 $V$，不是所有待测 $T$。取 $V$ 为自身块范数表（可同乘正系数），即得该邻域的原上界。第 5 节说明共轭下界能推出的范围及其限制。

秩一中心本身已有初等比较。以下用 [L07](L07-hanner-open-neighborhood.md) 的对称两列稳定性、正阵幂的合同估计及一个穿越零奇异值的相对余差估计，给出一致开邻域。经典证明，未 Lean。不主张首创，不是一般 $2\times n$ 的解。

## 1. 一个正阵合同估计

写 $\nu=q/2$，$\gamma=\nu/2=q/4\in(1/2,3/4]$。对 $A,B\succeq0$，有
$$
 \frac{\operatorname{tr}A^\nu+\operatorname{tr}B^\nu}{2}
      -\operatorname{tr}\big((A+B)/2\big)^\nu
   \asymp_q \|A^\gamma-B^\gamma\|_2^2 .\tag{2}
$$
证明：定义 $D(A,C)=\operatorname{tr}[A^\nu-C^\nu-\nu C^{\nu-1}(A-C)]$。在两谱基按基向量重叠模平方展开，标量项与 $(a^\gamma-c^\gamma)^2$ 可比（归一到 $a+c=1$，唯一零点均二阶消失），故 $D(A,C)\asymp_q\|A^\gamma-C^\gamma\|_2^2$。左侧等于 $[D(A,C)+D(B,C)]/2$ 在 $C=(A+B)/2$ 处的值，且对任意 $C$ 这两个余差的平均值都比它多 $D((A+B)/2,C)$。下界用三角不等式，上界取 $C=A$ 即得。

对任意可逆 $L$ 还有
$$
 \|(LAL^*)^\gamma-(LBL^*)^\gamma\|_2
 \lesssim_q \|L\|_\infty^{2\gamma}\|A^\gamma-B^\gamma\|_2 .\tag{3}
$$
先对正定阵证明。归一 $\|L\|_\infty=1$，在 Hilbert–Schmidt 空间记 $\mathcal T_A(H)=AH+HA,\ \mathcal L(H)=LHL^*$。一阶差商在谱基给出
$$
 \|D(A^\gamma)[H]\|_2\asymp_q
 \|\mathcal T_A^{\gamma-1} H\|_2 ,
$$
因为 $(x^\gamma-y^\gamma)/(x-y)$ 介于 $\gamma\max(x,y)^{\gamma-1}$ 与 $\max(x,y)^{\gamma-1}$ 之间。又
$$
 \mathcal L\mathcal T_A\mathcal L^*\preceq\mathcal T_{LAL^*}
$$
由 $LL^*\preceq I$ 在左右乘算子上直接展开。令 $\eta=2(1-\gamma)\in(0,1)$；$\mathcal L$ 是收缩，故
$$
 \mathcal L\mathcal T_A^\eta\mathcal L^*
 \preceq (\mathcal L\mathcal T_A\mathcal L^*)^\eta
 \preceq\mathcal T_{LAL^*}^\eta .
$$
这里第一步是对收缩的算子凹 Jensen，可把 $\mathcal L^*$ 补成等距，向 $\mathcal T_A$ 直和零块，再用压缩不等式；$x^\eta$ 的算子凹性和单调性均来自 $x/(x+\lambda)$ 的正积分表示，压缩不等式亦可由压缩后逆阵不超过逆阵压缩的 Schur 补直接得到。于是
$\|\mathcal T_{LAL^*}^{\gamma-1}\mathcal L\mathcal T_A^{1-\gamma}\|_{2\to2}\le1$。
这给出 $\|D((LAL^*)^\gamma)[LHL^*]\|_2\lesssim_q\|D(A^\gamma)[H]\|_2$，其中两侧 $D$ 均指在相应基点微分幂函数。沿正阵路径
$A(z)=((1-z)A^\gamma+zB^\gamma)^{1/\gamma}$
积分即得 (3)，再取极限处理奇异阵。对 $L^{-1}$ 应用 (3) 得反向比较。

## 2. 秩一亏量、两列切片和一条公共锚列

补零到同一方阶，记 $W_{ij}=T_{ij}/V_{ij}$，归一形状**不需要单位范数**。此后把 $W_{ij}$ 固定，考察
$$
 U_D=(D_{ij}W_{ij})_{ij},\qquad
 \mathcal G_D=\sum_{ij} D_{ij}J_q(D)_{ij}F(W_{ij})-F(U_D)
$$
在 $D=V$ 与 $D=V_0=uv^t$ 的差。写 $r_i=u_i^2,\ s_j=v_j^2$，令
$$
 C_j=\binom{u_1 W_{1j}}{u_2 W_{2j}},\quad
 M_j=C_j C_j^*,\qquad
 D_j=\sum_i r_i F(W_{ij})-\operatorname{tr}(C_j^*C_j)^\nu\ge0 .
$$
因 $J_q(V_0)=V_0$，
$$
 \mathcal G_{V_0}
 =\sum_j s_j D_j
   +\sum_j s_j\operatorname{tr}M_j^\nu-\operatorname{tr}\Big(\sum_j s_j M_j\Big)^\nu .
$$
对每一对列 $j,k$（允许相同），令 $\mathcal G_{jk}(u)$ 为只保留两列形状、权向量取 $u,(1,1)^t/\sqrt2$ 的秩一亏量。则由迹幂凸性
$$
 \mathcal G_{V_0}\ge\sum_{j,k}s_js_k\mathcal G_{jk}(u).
$$
事实上两列式的第一项为 $(D_j+D_k)/2$，第二项为 (2) 的左侧，且 $\sum_{j,k}s_js_k(M_j+M_k)/2=\sum_j s_j M_j$。

与等权行向量 $\bar u=(1,1)^t/\sqrt2$ 相比，
$$
                  \mathcal G_{jk}(u)\gtrsim_{q,\kappa}\mathcal G_{jk}(\bar u).\tag{4}
$$
第一项中 $D_j$ 是两矩阵 $W_{ij}^*W_{ij}$ 的加权 Jensen 亏量，作为第一权重的函数凹且两端为零，故至少为等权值的 $2\min(r_1,r_2)$ 倍。第二项中的 $M_j,M_k$ 由等权对应物同时作 $L=\operatorname{diag}(\sqrt2u_1,\sqrt2u_2)\otimes I$ 合同，故 (2)、(3) 及 $\|L^{-1}\|_\infty\le1/(\sqrt2\kappa)$ 即给 (4)。

因此有一锚列 $j_0$ 满足 $\sum_k s_k\mathcal G_{j_0 k}(\bar u)\lesssim\mathcal G_{V_0}$。先用两行独立左酉变换使 $X=W_{1j_0},\ Y=W_{2j_0}$ 都半正定，再分别用其余列的右酉变换使每个 $W_{2k}$ 半正定。这些变换对每一对 $(j_0,k)$ 同时给出 L07 的正形状约定。设
$$
 e_Y(B)=\operatorname{tr}Y^{q-2}(BB^*+B^*B),\quad H_{ij}=W_{ij}-Y,\qquad
 \mathcal E=\sum_{ij}s_j\big(F(H_{ij})+e_Y(H_{ij})\big).
$$
对各对用 L07 式 (6) 的 $z=1$，注意标量表同乘 $1/2$ 只使亏量乘 $2^{-q}$，遂得
$$
                              \mathcal E\lesssim\mathcal G_{V_0}. \tag{5}
$$
若只有一列，同样用该列的两个副本。以下所有隐常数只依赖 $q,\kappa$。

## 3. 张量基点奇异值变化时的一阶余差

令 $\mathcal B_F(A,B)=F(A)-F(B)-DF_B[A-B]$，$\mathcal J_D=U_D-D\otimes Y=(D_{ij}H_{ij})$。对同形矩阵 $K$ 写
$$
 e(K)=\operatorname{tr}(I_2\otimes Y^{q-2})KK^*
       +\operatorname{tr}(I_n\otimes Y^{q-2})K^*K .
$$
记 $\mathcal A(D,K)=\mathcal B_F(D\otimes Y+K,D\otimes Y)$。若 $\|D\|_\infty$ 有界，则
$$
 0\le\mathcal A(D,K)\lesssim F(K)+e(K). \tag{6}
$$
由 [L06b](L06b-dimension-free-diagonal.md) 式 (8) 的二阶余项，及对 $D$ 作奇异分解后带权 Hessian 界即得；标量酉基变换保持 $e(K)$ 不变，零谱不影响上界。

**穿越秩变的估计。** 若标量 $D$ 为矩形对角阵，在一个对角位置把非负奇异值 $h$ 改为 $h'$，其余保持不变，记为 $D'$。则
$$
 |\mathcal A(D',K)-\mathcal A(D,K)|
                 \lesssim_q |h'-h|^{q-2} e(K). \tag{7}
$$
作 Hermitian dilation，记 $A=\left(\begin{smallmatrix}0&D\otimes Y\\D^*\otimes Y&0\end{smallmatrix}\right)$、$B$ 为 $K$ 的相同 dilation。此时 $F$ 等于 dilation 上 $\operatorname{tr}|\,\cdot\,|^q$ 的一半。$A$ 与其对 $h$ 的导数同时对角化；变动特征值为 $\lambda_i=\pm h y_i$，其中 $y_i$ 为 $Y$ 的谱值。令 $g(x)=q|x|^{q-2}x$。当 $h>0$，$\mathcal A$ 对 $h$ 的导数为
$$
 \tfrac12\sum_i\dot\lambda_i\Big(g(A+B)_{ii}-g(\lambda_i)-g'(\lambda_i) B_{ii}\Big).
$$
用 $A+B$ 的谱分解和对 $a\ne0$ 的标量估计
$$
 |g(x)-g(a)-g'(a)(x-a)|\le C_q |a|^{q-3}(x-a)^2
$$
（按 $|a|$ 归一后，近切点用 Taylor，无穷远用 $q\le3$），每个括号绝对值至多 $C_q|\lambda_i|^{q-3}(B^2)_{ii}$；这是因为二次偏差的谱平均为 $((A+B-\lambda_i I)^2)_{ii}=(B^2)_{ii}$。$\lambda_i=0$ 的项若 $\dot\lambda_i=0$ 直接删去。于是导数绝对值 $\lesssim h^{q-3} e(K)$，用到 $\operatorname{diag}(I_2\otimes Y^{q-2},I_n\otimes Y^{q-2})$ 在该基中对变动特征向量的特征值即 $y_i^{q-2}$。积分并以连续性容许任一端为零，得 (7)。

**改变误差。** 若 $\mu\le1$ 且 $K,K'$ 均有 $F(K)+e(K),F(K')+e(K')\lesssim\mathcal E$，则
$$
 |\mathcal A(D,K+\mu K')-\mathcal A(D,K)|\lesssim\mu\mathcal E
                    \qquad(0\le\mu\le1). \tag{8}
$$
事实上实函数 $x\mapsto\mathcal A(D,K+xK')$ 凸，且由 (6) 在 $[-2,2]$ 上介于零与 $O(\mathcal E)$，故在 $[0,1]$ 上 Lipschitz 常数为 $O(\mathcal E)$。

## 4. 由秩一中心到正表邻域

$|V_{ij}-(V_0)_{ij}|\le\epsilon u_i v_j$ 给 $\|V-V_0\|_\infty\le\epsilon$（用 Hilbert–Schmidt 范数）。因此最大奇异值为 $1+O(\epsilon)$，次奇异值至多 $\epsilon$，首左右单位奇异向量可选为 $u+O(\epsilon),v+O(\epsilon)$，误差用欧氏范数。后一结论只需对单位奇异向量方程投影到 $u^\perp,v^\perp$，再用两端同号即可。取 $0<\epsilon\le1/4$；由 $V$ 的两条左谱线，
$$
 \|(VV^*)^{q/2-1}-uu^t\|_\infty\lesssim\epsilon^{q-2},
 \quad |J_q(V)_{ij}-u_i v_j|\lesssim\epsilon^{q-2}v_j .
$$
所以充分小的 $\epsilon$ 下全部 $J_q(V)_{ij}>0$，并有
$$
 |V_{ij}J_q(V)_{ij}-r_i s_j|\lesssim\epsilon^{q-2}s_j .\tag{9}
$$

若标量阵 $D$ 满足 $|D_{ij}|\le C v_j$，则
$$
                   F(\mathcal J_D)+e(\mathcal J_D)\lesssim\mathcal E .
$$
二次量直接求和。$F$ 用
$\|\mathcal J_D\|_q^2\le\sum_{ij}|D_{ij}|^2\|H_{ij}\|_q^2$
（分别按列和按行的 Gram 三角不等式），再用 $\sum s_j=1$ 和幂平均。故由 (8)，
$$
 |\mathcal A(V,\mathcal J_V)-\mathcal A(V,\mathcal J_{V_0})|
 \lesssim\epsilon\mathcal E .
$$

现在固定 $K=\mathcal J_{V_0}$。可用距恒等阵 $O(\epsilon)$ 的两侧正交旋转，将 $V$ 的首左右奇异向量送到 $u,v$（仅需各自在两向量张成平面内旋转）。$\mathcal A$ 在同时变换 $D,K$ 时不变，且 $K$ 的变化可写为 $\epsilon K'$，其中 $F(K')+e(K')\lesssim\mathcal E$，因两侧标量算子张量恒等与 $Y$ 权交换，且范数有界。用 (8) 还原 $K$ 只损失 $O(\epsilon\mathcal E)$。旋转后的 $V$ 与 $V_0$ 可同时作矩形对角化：首左右谱线相同，补空间内 $V_0$ 为零，任取使 $V$ 的余部对角化的正交基即可。故只改动至多两个奇异值，分别幅度为 $O(\epsilon)$，由 (7)
$$
 |\mathcal A(V,\mathcal J_V)-\mathcal A(V_0,\mathcal J_{V_0})|
                         \lesssim\epsilon^{q-2}\mathcal E . \tag{10}
$$

同 L07 式 (7)，常数项和一次项在张量基点抵消，逐项有
$$
 \mathcal G_D=
 \sum_{ij}D_{ij}J_q(D)_{ij}\,\mathcal B_F(W_{ij},Y)
                         -\mathcal A(D,\mathcal J_D).
$$
用 (6) 的单槽版和 (9)、(10)、(5)，
$$
 |\mathcal G_V-\mathcal G_{V_0}|
        \lesssim\epsilon^{q-2}\mathcal E
        \lesssim\epsilon^{q-2}\mathcal G_{V_0}.
$$
取 $\epsilon_*$ 足够小即得 $\mathcal G_V\ge\mathcal G_{V_0}/2\ge0$，并由 (5) 得取等必要性。充分性来自张量乘法。

## 5. 下界及量词限制

对偶给 $p=q/(q-1)$ 的任意输入加权式
$$
 \|T\|_p^p\ge\sum_{ij}\Lambda_{ij}^{1-p}\|T_{ij}\|_p^p .
$$
若低指数原表 $C=C_p(T)$ 有非负梯度 $J_p(C)$，且梯度（删去零列并允许同乘正常数）满足本定理对 $V$ 的条件，则将每个 $J_p(C)_{ij}$ 乘以对应块的单位 $q$ 对偶支撑，使用上界及 Hölder 即得普通下界 $\|T\|_p\ge\|C\|_p$；这里可直接令 $V=J_p(C)$，因为 $J_q(J_p(C))=C$。若一个原列为零，先删除。对每个固定的正秩一表及固定列数，$J_p$ 连续，故其某个开邻域内成立普通下界。此低指数邻域同样不限制矩阵尺寸，但不把它宣称为与最小标量列质量无关的统一半径：极小列在低指数梯度下可能相对放大。

**边界。** 给的是实标量表的逐格相对邻域，不是只要求次奇异值小；允许 $v_j\to0$ 时，异常小列仍需满足相对误差。未证明 $\kappa\to0$ 时有统一半径，也不主张通过连通性即可延拓至所有正表。证明中二维嵌入经 L06b、L07 引用 [Heinävaara](https://arxiv.org/abs/2310.03227)，不涉及 Davis 的批次计算或有符号定理。
