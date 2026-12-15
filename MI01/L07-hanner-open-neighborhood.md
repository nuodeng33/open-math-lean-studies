# L07：Hanner 对称表整族的无维数开邻域

**定理。** 固定 $2<q\le3$ 和 $0<\delta\le1$。写
$$
 V_0(z)=\begin{pmatrix}1&z\\z&1\end{pmatrix},\qquad
 V=\begin{pmatrix}e^s&0\\0&1\end{pmatrix}V_0(z)
    \begin{pmatrix}e^t&0\\0&1\end{pmatrix},
 \qquad \Lambda_{ij}=\frac{J_q(V)_{ij}}{V_{ij}^{q-1}},
 \qquad J_q(V)=(VV^t)^{q/2-1}V .
$$
这里 $V^t$ 表示转置，指数参数 $t$ 只用于右缩放。存在只依赖 $q,\delta$ 的 $\varepsilon>0$，使 $z\in[\delta,1]$、$|s|+|t|\le\varepsilon$ 时，对任意相容复矩形四块阵 $T$，
$$
 \boxed{\qquad
 \|T\|_q^q\ \le\ \sum_{ij}\Lambda_{ij}\|T_{ij}\|_q^q .
 \qquad} \tag{1}
$$
等号恰在补零及各块行、列独立酉变换后 $T=V\otimes W$ 时成立。所有块尺寸、秩均不受限制。第 5 节给普通上界与低指数下界的开邻域推论，含另一端 $z=0$ 附近的衔接。**这是开邻域而非所有正表**；不排除远离该族的两列或一般三列违例。

**已有结果与方法。** 正中心的普通上界直接来自 [Heinävaara 的 Schatten Hanner 不等式](https://arxiv.org/html/2310.03227v1)；以下不把中心本身当作新结果。关键是用同文二维实嵌入把 Hanner 亏量与二阶亏量比较，再对正行列缩放的误差作统一估计，而非从中心按连续性直接外推。沿用 [L06](L06-diagonal-hessian.md)、[L06b](L06b-dimension-free-diagonal.md) 的部分估计。经典证明，未 Lean，未主张首创。

## 1. Hanner 亏量支配微分亏量

记 $F(U)=\operatorname{tr}|U|^q$，$r=1-2/q,\ \nu=q/2$。补零使四块同阶，以 $W_{ij}=T_{ij}/V_{ij}$ 表示形状。用分块行列酉变换可使
$$
 (W_{ij})=\begin{pmatrix}X&N\\Y&Z\end{pmatrix},
 \qquad X,Y,Z\succeq0
$$
（先对角块，再在第二行、列用互逆酉变换处理 $Y$）。四块不要求各自单位范数。记
$$
 M=\operatorname{diag}(X,Z),\qquad H=\begin{pmatrix}0&N\\Y&0\end{pmatrix},\quad
 U_V=(V_{ij}W_{ij}),\qquad
 \mathcal G_{s,t}=\sum_{ij}V_{ij}J_q(V)_{ij}F(W_{ij})-F(U_V).
$$
所求为 $\mathcal G_{s,t}\ge0$。$s=t=0$ 时
$$
 \mathcal G_{0,0}=\alpha_z F(M)+\beta_z F(H)-F(M+zH),\qquad
 \alpha_z=\tfrac12[(1+z)^{q-1}+(1-z)^{q-1}],\quad
 \beta_z=\tfrac z2[(1+z)^{q-1}-(1-z)^{q-1}].
$$

先证明，其中常数对 $z\in[\delta,1]$ 一致，
$$
 \mathcal G_{0,0}\gtrsim
 \mathcal R:=rF(M)+(1-r)F(H)-\frac{D^2F_M[H,H]}{q(q-1)} .\tag{2}
$$
对非负数 $x,y$ 有
$$
 \alpha_z x^q+\beta_z y^q-
 \tfrac12[(x+zy)^q+|x-zy|^q]
 \ \gtrsim\ r x^q+(1-r)y^q-x^{q-2}y^2 .
$$
事实上令 $f(h)=((1+h)^q+|1-h|^q)/2$。则
$$
 h f''(h)-(q-1)f'(h)
 =\tfrac{q(q-1)}2\big[|1-h|^{q-2}-(1+h)^{q-2}\big]<0
 \quad(h>0).
$$
故 $u\mapsto f(z u^{1/q})$ 严格凹；左侧即关于 $x^q,y^q$ 在相等点的切平面亏量，除 $x=y$ 外严格正（$x=0$ 用 $\beta_z>z^q$，也由严格凹函数在一处的斜率大于其无穷远斜率得到）。归一 $x^q+y^q=1$，相等处两边均二阶消失，左侧二次系数一致严格正，故由紧性得比较。最后对 $(M,H)$ 用 [Heinävaara, Corollary 1.5 / Theorem 1.4](https://arxiv.org/html/2310.03227v1) 的二维实等距嵌入，将标量绝对值代入积分。因 $F(M+zH)=F(M-zH)$，而 $D^2F_M[H,H]$ 对应 $q(q-1)\int x^{q-2}y^2$，即得 (2)。

## 2. 微分亏量控制与公共张量的距离

记
$$
 e_Y(B)=\operatorname{tr}Y^{q-2}(BB^*+B^*B),\qquad
 \mathcal E=\sum_{B\in\{X-Y,Z-Y,N-Y\}}\big(F(B)+e_Y(B)\big).
$$
求和理解为三项，允许相同。将证 $\mathcal E\lesssim\mathcal R$，常数只依赖 $q$。

取 $X,Z$ 的谱基，谱值为 $x_i,y_j$；$N_{ij},Y_{ij}$ 用这两组基分别作输出、输入，注意 $Y=Y^*$。对每对谱值写 $u=x_i^q,\ v=y_j^q,\ m=u+v,\ w=m/2,\ \xi=(u-v)/m$；$m=0$ 的加权项视为零。沿用 L06 式 (2) 的 $L,K,E$。有
$$
 \frac{L(x,y)+K(x,y)}{q-1}
 =\int_0^1(\tau x+(1-\tau)y)^{q-2}\,d\tau
 \le\left(\frac{x+y}2\right)^{q-2}
 \le\left(\frac{x^q+y^q}2\right)^r.
$$
第一步用 $0<q-2\le1$。第二步在 $x\ne y$ 时严格，亏量至少为常数乘 $m^r\xi^2$，由 $m=1$ 上紧性和 $x=y$ 处二阶展开即得。于是对 $v_{ij}=(N_{ij},Y_{ij})^t$，
$$
 v_{ij}^*\left(w^r I-\frac{E(x_i,y_j)}{q-1}\right)v_{ij}
 \gtrsim m^r\big[\xi^2(|N_{ij}|^2+|Y_{ij}|^2)+|N_{ij}-Y_{ij}|^2\big].\tag{3}
$$
确实左侧为最大特征值亏量乘两模平方和，再加 $K|N_{ij}-Y_{ij}|^2/(q-1)$。$m=1$ 上靠近 $u=v$ 时 $K$ 一致正，其余由前一项控制。

对 $B=N,Y$，由 L06 式 (7) 的插值证明及 Young 不等式，
$$
 \begin{aligned}
 \sum_{ij} w^r |B_{ij}|^2
 &\le\left(\frac{F(X)+F(Z)}2\right)^r F(B)^{1-r}\\
 &\le \frac r2(F(X)+F(Z))+(1-r)F(B).
 \end{aligned}\tag{4}
$$
第一步适用于非归一质量：若两谱质量不同时，用各自归一化的 $u,v$，取混合权 $\theta=F(X)/(F(X)+F(Z))$；零质量用极限。将 (3) 求和加上 (4) 的总亏量恰受 $\mathcal R$ 控制。又
$|w^r-(u^r+v^r)/2|\lesssim m^r\xi^2$。故
$$
 \begin{aligned}
 D_X(B)&:=rF(X)+(1-r)F(B)-\operatorname{tr}X^{q-2} BB^*\lesssim\mathcal R,\\
 D_Z'(B)&:=rF(Z)+(1-r)F(B)-\operatorname{tr}Z^{q-2} B^*B\lesssim\mathcal R,\\
 &\sum_{ij}m^r|N_{ij}-Y_{ij}|^2\lesssim\mathcal R . 
 \end{aligned}\tag{5}
$$
前两式的左端都非负，先相加再分别估计。

为明确未归一化的步骤，记
$\mathcal B_F(A,B)=F(A)-F(B)-DF_B[A-B]$。
同 L06b §2，$D_X(Y)$ 按 $X,Y$ 的谱基重叠模平方展开时，每对谱值的项为
$r x^q+(1-r)y^q-x^{q-2} y^2$。由齐次性及 $x^q+y^q=1$ 上相等点的二阶比较，该项控制
$x^q-y^q-q y^{q-1}(x-y)$ 和 $y^{q-2}(x-y)^2$。因此
$$
 \mathcal B_F(X,Y)+e_Y(X-Y)\lesssim\mathcal R .
$$
对 $Z$ 同理。用未归一化的 Clarkson
$F((A-B)/2)+F((A+B)/2)\le(F(A)+F(B))/2$
及凸性，有 $F(X-Y)\le2^{q-1}\mathcal B_F(X,Y)$，$Z-Y$ 同理。

令 $B=(N+Y)/2$，将 $D_X(B)\ge0$ 与 (5) 合用，得
$$
 (1-r)\left[\tfrac12(F(N)+F(Y))-F(B)\right]
 \le \tfrac12[D_X(N)+D_X(Y)]+\tfrac14\operatorname{tr}X^{q-2}(N-Y)(N-Y)^*
 \lesssim\mathcal R .
$$
故 Clarkson 给 $F(N-Y)\lesssim\mathcal R$。对 $A_1=\operatorname{diag}(X,Z),A_2=\operatorname{diag}(Y,Y)$ 及只有右上块为 $N-Y$ 的方向，由 L06b 式 (8)、(9) 和 (5) 最后一式，将带权二次量从 $X,Z$ 转到 $Y$，得 $e_Y(N-Y)\lesssim\mathcal R$。这就证明
$$
                       \mathcal E\lesssim\mathcal R\lesssim\mathcal G_{0,0} . \tag{6}
$$

## 3. 两侧缩放的微分不被奇异谱放大

以下 $|s|,|t|\le1$，各常数只依赖 $q,\delta$。记 $U=V\otimes Y,\ B=U_V-U$。线性项精确抵消：
$$
 \mathcal G_{s,t}=
 \sum_{ij} V_{ij}J_q(V)_{ij}\,\mathcal B_F(W_{ij},Y)
 -\mathcal B_F(U+B,U).\tag{7}
$$
因为 $\sum_{ij} V_{ij} J_q(V)_{ij}=F(V)$ 且 $J_q(V\otimes Y)=J_q(V)\otimes Y^{q-1}$。由 L06b 式 (8) 的 Taylor 余项和二次型比较，
$$
 0\le\mathcal B_F(W_{ij},Y)\lesssim\mathcal E,\qquad
 0\le\mathcal B_F(U+B,U)\lesssim\mathcal E. \tag{8}
$$
后者只需将 $V$ 作奇异值分解，$U$ 在新基中半正定，各块扰动是原误差块的有界线性组合，权为标量奇异值的 $q-2$ 次幂乘 $Y^{q-2}$。不需要这些标量或 $Y$ 的逆。$V_{ij}J_q(V)_{ij}$ 的一阶导有界，即使 $z=1$，也由有限维 $F\in C^2$ 直接得到。

关键是对 (7) 最后一项也有
$$
 |\partial_s\mathcal B_F(U+B,U)|+
 |\partial_t\mathcal B_F(U+B,U)|\lesssim\mathcal E .\tag{9}
$$
设 $P=P_0\otimes I$，$P_0$ 为二阶第一轴投影，$\psi(W)=\operatorname{tr}P(WW^*)^\nu$。因 $\partial_s$ 同时将 $U,B$ 左乘生成元 $P$，直接微分给出
$$
 \partial_s\mathcal B_F(U+B,U)=q\,\mathcal B_\psi(U+B,U).
$$
这里 $\mathcal B_\psi$ 是同一一阶余差记号，不假设 $\psi$ 凸。令 $Q_0=UU^*,\ Q_1=(U+B)(U+B)^*,\ f(Q)=Q^\nu$。则
$$
 \mathcal B_\psi(U+B,U)=
 \operatorname{tr}P\big[f(Q_1)-f(Q_0)-Df_{Q_0}[Q_1-Q_0]\big]
 +\operatorname{tr}P Df_{Q_0}[BB^*].\tag{10}
$$
因 $1<\nu\le3/2$，$f$ 算子凸，故方括号半正定。也可由
$$
 f(x)=\frac{\sin(\pi(\nu-1))}{\pi}
       \int_0^\infty \lambda^{\nu-2}\frac{x^2}{x+\lambda}\,d\lambda
$$
看出，其中 $x^2/(x+\lambda)=x-\lambda+\lambda^2/(x+\lambda)$ 算子凸。奇异点的微分可对 $x_+^\nu$ 作 $C^1$ 函数演算；沿正锥线段取右微分即可。方括号的迹为
$$
 \mathcal B_F(U+B,U)-\nu\operatorname{tr}Q_0^{\nu-1}BB^*
 \le\mathcal B_F(U+B,U)\lesssim\mathcal E .
$$
第二项按差商的迹自伴性转为
$\operatorname{tr}(Df_{Q_0}[P])BB^*$。由 $Q_0=(VV^t)\otimes Y^2$，
$$
 Df_{Q_0}[P]=Df_{VV^t}[P_0]\otimes Y^{q-2};
$$
在 $Y$ 的每个特征空间按齐次性即得，零特征值处导数为零。二阶因子的范数有界，故此项绝对值 $\lesssim\mathcal E$。右缩放改用 $W^*W$ 即同理，(9) 得证。

## 4. 支撑不等式及取等

由 (7)–(9) 及 (6)，
$$
 |\mathcal G_{s,t}-\mathcal G_{0,0}|
 \le C(|s|+|t|)\mathcal E
 \le C'(|s|+|t|)\mathcal G_{0,0}.
$$
取 $\varepsilon$ 足够小，得到 $\mathcal G_{s,t}\ge\mathcal G_{0,0}/2\ge0$。若取等，(6) 给出 $X=Y=Z=N$，反向即张量等式。$\Lambda_{ij}$ 在中心均严格正（$\alpha_z,\beta_z>0$），缩小统一邻域后仍然如此。故还可取加权范数的对偶：
$$
 \|T\|_p^p\ge\sum_{ij}\Lambda_{ij}^{1-p}\|T_{ij}\|_p^p,\qquad p=q/(q-1).
$$
这是任意两列表的支撑式，不能对随意的输入把右端直接改成压缩范数。

## 5. 普通比较的开邻域

若 $C_q(T)=V$，(1) 的右端就是 $F(V)$。该结论还允许 $V$ 同乘正标量、交换行或列。对任意正表 $D=(d_{ij})$，必要时交换列使 $\det D\ge0$，则
$$
 z=\sqrt{\frac{d_{12}d_{21}}{d_{11}d_{22}}}\le1,\qquad
 e^s=\frac{d_{12}}{z d_{22}},\quad e^t=\frac{d_{21}}{z d_{22}},\qquad D=d_{22}V .
$$
所以对任意固定 $0<z_0\le1$，$V_0(z_0)$ 的一个标量开邻域内均有普通上界，$z_0=1$ 时在行列置换后使用。对低指数 $p$ 亦然：$J_p(V_0(z_0))$ 为正标量乘 $V_0(z_1)$，其中
$$
 z_1=\frac{(1+z_0)^{p-1}-(1-z_0)^{p-1}}
           {(1+z_0)^{p-1}+(1-z_0)^{p-1}}\in(0,1].
$$
因 $J_p$ 连续，原表在足够小的邻域内，其梯度仍逐项正且落入上界邻域。按 L06a §4 对偶支撑和 Hölder 得下界。这里不需要带负梯度的比较。

最后 $z_0=0$ 用 L06b §5–6；低指数含负梯度时明确依赖该处引用的 [Davis Signed](https://itsdavis.com/solved-conjectures/results/audenaert-norm-compression/signed/)。由 $\{V_0(z):0\le z\le1\}$ 紧性，取上述开集的并，得到**归一化 Hanner 全族的一致正宽邻域**，其中零元素处按非负表的相对拓扑理解。没有给出具体半径。单靠开邻域和连通性不能外推到全部表。
