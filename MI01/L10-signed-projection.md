# L10：低指数的一条任意稀负梯度列，用谱投影选择对偶补槽

**定理。** 固定 $2<q\le3$，$p=q/(q-1)$，$\kappa>0$。存在只依赖 $q,\kappa$ 的常数 $r_*,\delta_*>0$，有如下性质。取任意有限相容复矩形两行多列块阵 $T$，记 $C=(\|T_{ij}\|_p)_{ij}$，$V=J_p(C)$，其中 $J_p$ 在奇异值分解中将每个奇异值换成 $p-1$ 次幂，零仍为零。非零表 $C$ 按首奇异值为 $1$ 归一，次奇异值 $r\le r_*$，首左单位奇异向量 $u$ 满足 $u_i\ge\kappa$。若 $V$ 至多一列含严格负项，且对该列（如存在）有
$$
         |w^t C_j|\le\delta_*\,u^t C_j,\qquad w\perp u,\quad \|w\|_2=1,
         \tag{1}
$$
则
$$
                        \boxed{\quad\|T\|_p\ge\|C\|_p .\quad}
$$

与 [L09b](L09b-spectral-neighborhood.md) 不同，(1) 右侧**没有**趋零的 $r^{(2-p)/2}$ 因子。因此只要求含负梯度列在原表中的方向足够靠近主方向，不要求其质量下限，亦不要求偏角随全表次奇异值按某个幂次衰减。其余梯度非负列方向不限。特别地，正秩一中心的逐项相对邻域内，只要主左谱线离轴且至多一列含负梯度，就有与最小列质量、列数和块尺寸均无关的半径。最后这点由 L09 §4 的左右奇异向量扰动估计立得。

这是原低指数下界，不是取绝对值后的梯度上界。工具是 L09b 的非负列尖锐支撑及相对亏量，另在 Gram 层**先扣掉横向主项**，再沿异常形状的谱投影收缩负槽。以下给经典证明，未 Lean，未主张首创。仍未覆盖远偏角的负梯度列、主方向趋轴或全表次奇异值不小等情形。

## 1. 两个迹幂估计

置
$$
 s=q/2,\quad \alpha=q-2,\quad\beta=s-1=\alpha/2,\quad
 F(A)=\operatorname{tr}|A|^q,\qquad
 \mathfrak D(A,B)=\operatorname{tr}(A^s-B^s-sB^\beta(A-B))
$$
（$\mathfrak D$ 的两个变量均半正定）。使用 [L08a](L08a-dominant-column.md) §1 的结论：
$$
 \mathfrak D(A,B)\asymp_q\mathcal H_{A+B}(A-B),\qquad
 \mathcal H_H(E)=c_s\int_0^\infty \lambda^\beta
   \|(H+\lambda I)^{-1/2} E(H+\lambda I)^{-1/2}\|_2^2\,d\lambda .
 \tag{2}
$$
$\mathcal H_H(E)$ 随基点 $H$ 增大而减小，且由沿线段积分，
$\mathfrak D(A+Z,B+Z)\le\mathfrak D(A,B)$ 对 $Z\succeq0$ 成立。另由双谱基展开（在 $a+b=1$ 上比较连续标量比值，唯一零点二阶消失），
$$
 \mathfrak D(A,B)\asymp\|A^{s/2}-B^{s/2}\|_2^2
 \asymp\sum_{i,j}(a_i+b_j)^{\beta-1}(a_i-b_j)^2|\langle e_i,f_j\rangle|^2,
 \tag{3}
$$
其中 $A e_i=a_i e_i,\ B f_j=b_j f_j$，双零项记零。以下各隐常数只依赖 $q,\kappa$，如带下标另可依赖该下标。

**近三角估计。** 对任意 $\varepsilon>0$ 及半正定 $A,B,D$，
$$
 \mathfrak D(A,D)\le(1+\varepsilon)\mathfrak D(A,B)
                         +C_\varepsilon\mathfrak D(B,D). \tag{4}
$$
这里只由 (3) 的范数等价未必给出首项的 $1+\varepsilon$，故补证。令 $K=B^\beta-D^\beta$，$h=1-\beta$，$z=s/\beta>2$，$d_1=\mathfrak D(A,B),d_2=\mathfrak D(B,D)$。有
$$
        \operatorname{tr}K^2 B^h+\|K\|_z^z\lesssim d_2 .\tag{5}
$$
首项由双谱基展开：$(b^\beta-d^\beta)^2 b^{1-\beta}\lesssim(b^{s/2}-d^{s/2})^2$。次项由 $z$ 次幂 Schatten 函数的一阶余差控制 $z$ 次增量；在 $D^\beta$ 展开至 $B^\beta$，余差是 $(s-1)^{-1}\mathfrak D(D,B)$，由 (3) 与 $d_2$ 可比。该增量控制是 [L08](L08-triangular-stability.md) §2 的中点证明，也适用 $z\ge4$：对 $l=z/2\ge2$，用 $A_0$ 谱基及标量 Jensen 得 $\operatorname{tr}A_0(A_0+B_0)^{l-1}\ge\operatorname{tr}A_0^l$，再加 $B_0$ 对应式即为所需正阵超可加性。

又置 $E=A^{s/2}-B^{s/2}$。因 $A^s\preceq2B^s+2E^2$，分数幂算子单调、L08 式 (8) 的 Ky Fan 估计及 Hölder 给
$$
 \operatorname{tr}K^2 A^h
 \lesssim\operatorname{tr}K^2 B^h+\|K\|_z^2\|E\|_2^{2h/s}
 \lesssim d_2 +d_2^{2\beta/s}d_1^{h/s}.
$$
这里 $2/z+h/s=1$。在 $A,B$ 双谱基上用 (3) 及 Cauchy–Schwarz，
$$
 |\operatorname{tr}K(A-B)|\lesssim
 d_1^{1/2}(\operatorname{tr}K^2(A^h+B^h))^{1/2}
 \lesssim d_1^{1/2}d_2^{1/2}+d_1^{1/s}d_2^{\beta/s}.
$$
最后用 $\mathfrak D(A,D)=d_1+d_2+s\operatorname{tr}K(A-B)$ 及 Young，得 (4)。

**正谱投影。** 设 $S,D\succeq0$，$P=1_{(0,\infty)}(S-D)$，$Q=(S-D)_+$。有
$$
           \operatorname{tr}P D^s\le\operatorname{tr}P S^s,\qquad
           \operatorname{tr}Q^s\le\operatorname{tr}P S^s . \tag{6}
$$
第二条因 $Q\preceq PSP$ 且 $\operatorname{tr}(PSP)^s\le\operatorname{tr}P S^s$（在压缩的谱基用 Jensen）。为证首条，用
$x^s=c'_s\int_0^\infty\lambda^{s-2} x^2/(x+\lambda)\,d\lambda$。写 $R=(D+\lambda I)^{-1}$，因 $S\preceq D+Q$，
$$
 (S+\lambda I)^{-1}-R
  \succeq(D+Q+\lambda I)^{-1}-R
  \succeq -RQR .
$$
后一步由 $(I+H)^{-1}\succeq I-H$。因此在 $x^2/(x+\lambda)=x-\lambda+\lambda^2/(x+\lambda)$ 的差上取 $P$ 加权迹，得下界 $\operatorname{tr}Q-\lambda^2\operatorname{tr}P RQR\ge0$，证明 (6)。

## 2. 坐标、秩一锚点和对偶目标

可删零列。无严格负项由 L09b；余下 $r>0$，令
$$
 \sigma=r^{p-1},\quad\tau=\sigma^\alpha=r^{2-p}.
$$
把唯一含负项的列置于最后，按需交换两行使该列为 $d=(a,-b)^t$，$a,b>0$，其余非负列组成 $V_G$。取 $w=(u_2,-u_1)^t$，在正交基 $(u,w)$ 写
$$
 d=ux+wy,\quad x=u^t C_j>0,\quad y=u_2 a+u_1 b>0,\qquad
 J_q(V)=C,\qquad M=(VV^t)^\beta=uu^t+\tau ww^t .
$$
$C_j=ux+\tau wy$，(1) 即 $\delta:=\tau y/x\le\delta_*$。写各列 $V_k=u x_k+w y_k$，有 $\sum x_k^2=1,\sum y_k^2=\sigma^2,\sum x_k y_k=0$，特别
$$
            y\le\sigma,\qquad x^2+y^2/\sigma^2\le1. \tag{7}
$$
第二式来自两条归一坐标行正交。若 $y/x\le 2/\kappa$，则 $\tau y^2/x^2\le 4\tau/\kappa^2$，缩小 $r_*$ 即由 L09b。故设 $y/x>2/\kappa$，并取 $\delta_*\le\kappa/2$，于是
$$
        a\asymp b\asymp y,\qquad C_{1j}\asymp C_{2j}\asymp x,
        \qquad \nu:=b C_{2j}\asymp xy .
        \tag{8}
$$

对 $G$ 中各正槽，取 $T_{ik}$ 的单位 Schatten $q$ 对偶支撑 $W_{ik}$，使 $\operatorname{Re\,tr}W_{ik}^*T_{ik}=C_{ik}$；零系数槽任意。定义 $U_G=(V_{ik}W_{ik})_{k\in G}$。补零到共同方阶。删去 $d$ 后 $\|V_G V_G^t-uu^t\|_\infty\lesssim\sigma^2$，故 $V_G$ 首奇异值在 $[1/2,2]$ 内，首左奇异向量各分量至少为 $\kappa/2$，其次奇异值不超过 $\sigma$。缩小 $r_*$，可用 L09b 的上界及其定量式 (9)；按该文选取锚列和分块酉基，**同步**变换原表、对偶支撑，得到共同锚 $Y\succeq0$。记
$$
 b_L=F(L)-F(Y)-q\operatorname{Re\,tr}Y^{q-1}(L-Y),\qquad
 \ell(H)=\operatorname{tr}Y^\alpha HH^*,\quad k_L=b_L-s\ell(L-Y)=\mathfrak D(LL^*,Y^2).
$$
$k_L\ge0$，$L\succeq0$ 时 $k_L\asymp b_L$；$b_L\gtrsim F(L-Y)+\ell(L-Y)+\ell((L-Y)^*)$，见 L08a §2、L08 式 (7)。

令 $U_{G0}=V_G\otimes Y,\ H=U_G-U_{G0},\ P_G=U_G U_G^*,\ Q_G=U_{G0}U_{G0}^*$，以及
$$
 D_G=\sum_{k\in G,i} V_{ik}\|V_k\|_2 b_{W_{ik}},\qquad
 C_G(N)=\sum_{k\in G,i} V_{ik}(NV_k)_i b_{W_{ik}}
      -s\operatorname{tr}(N\otimes Y^\alpha)HH^* .
$$
则对固定充分小的 $\varepsilon_0>0$，再取 $r_*$ 足够小，得
$$
 C_G(M)-(1+\varepsilon_0)\mathfrak D(P_G,Q_G)\gtrsim D_G,\qquad
        F(H)+\operatorname{tr}(I_2\otimes Y^\alpha)HH^*\lesssim D_G. \tag{9}
$$
确切地，先用 $M_G=(V_GV_G^t)^\beta$。L09b 式 (9) 中的核心权与 $V_{ik}\|V_k\|_2$ 可比，异常非负列的权亦然，归一化只改变有界因子。故 $C_G(M_G)-\mathfrak D(P_G,Q_G)\gtrsim D_G$，且 $0\le\mathfrak D(P_G,Q_G)\le C_G(M_G)\lesssim D_G$。又 $\|M-M_G\|_\infty\le\|d\|_2^\alpha\lesssim\tau$，权变动只给 $O(\tau D_G)$；第二式同 L08a 式 (13) 的平方拼接和 Jensen。故 (9) 成立。

在已固定的两行基下，为最后一列正槽取单位对偶支撑 $W$，同步作该列右酉变换使 $W\succeq0$。负槽稍后选择 $Z$，写
$$
 U=[U_G,U_j],\qquad U_j=\binom{aW}{-b Z}.
$$
若能证明
$$
 F(U)\le\sum_{k\in G,i} V_{ik} C_{ik} F(W_{ik})
                        +a C_{1j} F(W)-\nu F(Z),
 \qquad \|Z\|_q\le1,\tag{10}
$$
则原下界成立。事实上右侧等于 $L+\nu(1-F(Z))$，其中 $L=\|C\|_p^p$。又 $\operatorname{Re\,tr}U^*T\ge L+\nu(1-\|Z\|_q)$，因为负槽的配对用 Hölder 上界后乘了负数。代入
$$
 (q-1)\|T\|_p^p\ge q\operatorname{Re\,tr}U^*T-F(U)
$$
并用 $q(1-t)\ge 1-t^q$ 得证。不假设负槽本身与正槽共线。

## 3. 谱投影带来的真实增益

置 $S=WW^*$，选 $K>1$ 为稍后固定的大常数，定义
$$
 R^\alpha=K y/x,\quad P=1_{(0,\infty)}(S-R^2Y^2),\quad
 Q=(S-R^2Y^2)_+,\quad B=\operatorname{tr}P S^s,\qquad Z=(I-P)W .
$$
于是 $\|Z\|_q\le1$，且压缩 Jensen 给 $F(Z)\le F(W)-B$。有
$$
 \ell(PW)\le R^{-\alpha} B,\qquad
 0\le\operatorname{tr}Y^\alpha P S\le 2R^{-\alpha}B,\qquad
 \operatorname{tr}Q^s\le B. \tag{11}
$$
第一式因 $P Y^\alpha P\preceq(PY^2P)^\beta\preceq R^{-\alpha}(PSP)^\beta$，用分数幂压缩凹性和单调性。第二式把 $P S=Q+R^2 P Y^2$ 代入；$Q\preceq PSP$，故第一项由第一式控制，第二项为 $R^2\operatorname{tr}P Y^q\le R^{-\alpha} B$，用了 (6)。最后一条同 (6)。

令 $\Sigma=(VV^t)\otimes Y^2$，$P'_j=U_jU_j^*$。由 L09b 式 (5) 的一阶精确消去，(10) 的右侧减左侧为
$$
 C_G(M)+C_j(M)-\mathfrak D(P_G+P'_j,\Sigma),\qquad
 C_j(M)=a C_{1j} k_W-\nu k_Z-s ab M_{12}\ell(W-Z).
 \tag{12}
$$
此处 $M_{12}$ 是原始行基下的矩阵元。因为 $a C_{1j}-\nu=x^2+\tau y^2$，且
$$
 k_W-k_Z=F(W)-F(Z)-s\operatorname{tr}Y^\alpha(S-ZZ^*)
                \ge(1-4sR^{-\alpha})B ,
$$
由 (8)、(11) 取 $K$ 足够大并固定，得到某个 $c>0$ 使
$$
                    C_j(M)\ge(x^2+\tau y^2)k_W+cxy B . \tag{13}
$$
这里 $s ab M_{12}\ell(PW)\lesssim y^2 R^{-\alpha}B=xy B/K$。不把 $k_W$ 和 $B$ 混为同一个量。

## 4. 横向主项的精确扣除

本节起对两个块行用正交基 $(u,w)$ 计算 Gram；它不改变整阵的迹函数。写
$$
 \gamma=\sigma^2-y^2,\quad \Xi=\gamma Y^2+y^2 S,\quad
 R_0=\begin{pmatrix}Y^2&0\\0&\Xi\end{pmatrix},
 \qquad \Sigma=\begin{pmatrix}Y^2&0\\0&\sigma^2Y^2\end{pmatrix}.
$$
由迹幂凸性（权 $y^2/\sigma^2$），
$$
                    \mathfrak D(R_0,\Sigma)\le \tau y^2 k_W . \tag{14}
$$
右侧与 (13) 中的大项同系数，下面不能对 (14) 乘大于一的常数。

先在最后一列暂用 $W$ 而不收缩：$P_j=(d d^t)\otimes S$，$R_1=Q_G+P_j$。在当前基下，
$$
 R_1-R_0=\begin{pmatrix}x^2&xy\\ xy&0\end{pmatrix}\otimes(S-Y^2),
 \quad
 R_1+R_0\succeq c_0\operatorname{diag}(Y^2+x^2 S,\ \gamma Y^2+y^2 S)
 \tag{15}
$$
其中 $c_0>0$ 绝对。事实上 $S$ 的系数为 $\left(\begin{smallmatrix}x^2&xy\\xy&2y^2\end{smallmatrix}\right)$，对角归一后的非对角模为 $1/\sqrt2$。$Y^2$ 的系数为 $\left(\begin{smallmatrix}2-x^2&-xy\\-xy&2\gamma\end{smallmatrix}\right)$，由 (7) 有 $x^2\sigma^2\le\gamma$，归一后非对角模至多 $1/\sqrt2$。

据此
$$
                            \mathfrak D(R_1,R_0)\lesssim \tau x^2 k_W. \tag{16}
$$
证明：用 (2) 和 (15)。左上角的贡献由 $Y^2+x^2 S\succeq x^2(Y^2+S)$ 至多为
$O(x^4(x^2)^{s-2} k_W)=O(x^q k_W)$。非对角两项相同，去掉基点左上的 $x^2 S$ 和右下的 $\gamma Y^2$ 后，一项至多为常数乘
$$
 x^2 y^2\int_0^\infty\lambda^\beta
 \|(Y^2+\lambda I)^{-1/2}(S-Y^2)(y^2 S+\lambda I)^{-1/2}\|_2^2\,d\lambda .
$$
在 $Y^2,S$ 的左右谱基，取相应特征值 $v,t$；被积系数有
$$
 \int_0^\infty\frac{\lambda^\beta\,d\lambda}{(v+\lambda)(y^2 t+\lambda)}
 \lesssim \max(v,y^2t)^{\beta-1}
 \lesssim y^{2\beta-2}(v+t)^{\beta-1}.
$$
用较小分母至少为 $\lambda$ 并换元即可，双零项配零。乘 $(v-t)^2$ 及谱基重叠模平方求和，由 (3) 得 $O(x^2 y^\alpha k_W)$。$x\lesssim y\le\sigma$，得 (16)。注意这里使用的是两个不同的谱基。

恢复实际负槽，$R_2=Q_G+P'_j$。由加入共同正阵的递减性，
$$
 \mathfrak D(R_2,R_1)\le\mathfrak D(P'_j,P_j)\lesssim y^q B . \tag{17}
$$
末步说明：单列矩阵 $d\otimes W$ 增加 $\binom0{bPW}$，Gram 余差不超过矩阵 $F$ 的一阶余差。由 L08 式 (7) 沿线段积分，后者至多为常数乘
$$
      y^q\big[F(PW)+\operatorname{tr}S^\beta P S P
                         +\operatorname{tr}(W^*W)^\beta W^*P W\big]\lesssim y^q B .
$$
第一项压缩 Jensen，末项即 $B$，中间一项用 $PS^\beta P\preceq(PSP)^\beta$。因 $W$ 为正半定，此处也可直接用同一谱基。

对 (4) 取中间点 $R_2$，再用 (3) 的范数三角式、(16)、(17)，得
$$
 \begin{aligned}
 \mathfrak D(P_G+P'_j,R_0)
 &\le (1+\varepsilon_0)\mathfrak D(P_G,Q_G)
              +C_{\varepsilon_0}\big(\tau x^2 k_W+y^q B\big).
 \end{aligned}\tag{18}
$$
这里用 $\mathfrak D(P_G+P'_j,R_2)\le\mathfrak D(P_G,Q_G)$。与 (14) 合并时必须用三点**恒等式**，得到
$$
 \mathfrak D(P_G+P'_j,\Sigma)=\mathfrak D(P_G+P'_j,R_0)
 +\mathfrak D(R_0,\Sigma)
 +s\operatorname{tr}\Omega\,[(P_G-Q_G)_{22}+(P'_j-P_j)_{22}],
 \quad\Omega=\Xi^\beta-\tau Y^\alpha . \tag{19}
$$
下标 $22$ 指当前正交基下的横向块，且 $(R_1-R_0)_{22}=0$。

## 5. 控制横向三点交叉，完成证明

**收缩引入的横向交叉。** 有
$$
                \operatorname{tr}\Omega(P'_j-P_j)_{22}\lesssim \tau y^2 B . \tag{20}
$$
的确，令 $\zeta=u_1 b/y\in[0,1]$，则
$$
 (P'_j-P_j)_{22}=y^2[-\zeta(P S+S P)+\zeta^2 P S P].
$$
由于
$$
                 P S=\frac{R^2 P\Xi+\gamma Q}{\gamma+y^2R^2},
$$
$\operatorname{tr}\Xi^\beta P S$ 是非负实数。又 $P\Xi P\preceq (\gamma/R^2+y^2)PSP$，故 $\operatorname{tr}\Xi^\beta P S P\le(\gamma/R^2+y^2)^\beta B\le\tau B$。剩下涉及 $Y^\alpha$ 的项由 (11) 控制。这只给所需单侧上界，不假设 $P$ 与 $S$ 交换。

**其余各列的一阶横向项。** 在当前基下记 $H$ 第二块行为 $H_2=(H_{2k})_{k\in G}$。则
$$
 (P_G-Q_G)_{22}=H_2H_2^*+\sum_{k\in G}y_k(YH_{2k}^*+H_{2k}Y).
$$
由 (5) 或双谱基估计，以及 (14)，
$$
 \|\Omega Y^{1-\beta}\|_2^2
    \lesssim \sigma^{2\beta-2}\mathfrak D(\Xi,\sigma^2 Y^2)
    \lesssim \sigma^{-2}\tau^2 y^2 k_W .
$$
配 $\sum_{k\in G}\operatorname{tr}Y^\alpha H_{2k}^*H_{2k}\lesssim D_G$ 并用 $\sum y_k^2\le\sigma^2$，得到
$$
 \left|\operatorname{tr}\Omega\sum_{k\in G}y_k(YH_{2k}^*+H_{2k}Y)\right|
                  \lesssim \tau y\sqrt{k_W D_G}
                  \le C\delta(x^2 k_W+D_G). \tag{21}
$$
这里需注意加权方向：$\operatorname{tr}\Omega Y H_{2k}^*$ 需要右权，即 $\operatorname{tr}Y^\alpha H_{2k}^*H_{2k}$。此权同样由 $D_G$ 控制，因为 $H_{2k}$ 是原两行误差的有界标量线性组合，而 $b_L$ 同时控制两侧二次量。具体地，对该迹使用 $\Omega Y^{1-\beta}$ 与 $H_{2k}Y^\beta$ 的 Hilbert–Schmidt 配对；不把 $H_{2k}$ 当作自伴。

**其余各列的二次横向项。** 由 $S\preceq R^2 Y^2+Q$，
$$
 \Xi^\beta\preceq(\gamma+y^2R^2)^\beta Y^\alpha+E,\qquad
 E\succeq0,\quad \|E\|_{s/\beta}\le y^{2\beta} B^{\beta/s}.
$$
取 $E$ 为 $( (\gamma+y^2 R^2)Y^2+y^2Q)^\beta$ 与首项之差，用 L08 式 (8) 和 (11)。又 $(\gamma+y^2R^2)^\beta\le\tau+K\delta$。Hölder 及 Young 遂给任意 $\epsilon>0$，
$$
 \operatorname{tr}\Omega H_2 H_2^*
   \le C(\tau+K\delta)D_G+C y^{2\beta} B^{\beta/s} D_G^{1/s}
   \le [C(\tau+K\delta)+\epsilon]D_G+C_\epsilon y^q B . \tag{22}
$$
这里 $F(H_2)\lesssim D_G$ 由 (9)。这是引入谱投影的关键：若直接以 $F(W)=1$ 估计而没有 $B$，此项不能被 (13) 的额外增益一致控制。

最后 $y^q\le\tau y^2=\delta xy$。将 (14)、(18)–(22) 代入 (12)，用 (9)、(13) 后，两处 $\tau y^2 k_W$ **精确抵消**。剩下正主项至少是 $c'(D_G+x^2k_W+xyB)$，误差至多
$$
 \big(C_{\varepsilon_0,K}(\tau+\delta)+C\epsilon\big)(D_G+x^2k_W)
                  +C_{\varepsilon_0,\epsilon,K}\delta xyB .
$$
先固定 (9) 的 $\varepsilon_0$ 及 (13) 的 $K$，再固定充分小的 $\epsilon$，最后缩小 $r_*,\delta_*$，即可得 (10)，完成证明。

**覆盖的增量。** 取 L09b §5 构造的 $z=\sigma\tau^{3/4}$，则 $\delta\to0$，而 $\tau y^2/x^2\to\infty$；这类例子已由本定理覆盖。若改取 $z=L\sigma\tau$（固定 $L$ 充分大），仍有 $\delta\to1/(\sqrt2 L)<\delta_*$，不要求异常列相对偏角趋零。两者均可保留前两条正梯度列的斜率不同。本文不对 $\delta$ 接近任意可行上界、或同时多条负梯度列作比较。对 L09b 的依赖沿袭 L09、L07 中 [Heinävaara](https://arxiv.org/abs/2310.03227) 的二维实等距嵌入，并未把这些先行结果归为本研究。
