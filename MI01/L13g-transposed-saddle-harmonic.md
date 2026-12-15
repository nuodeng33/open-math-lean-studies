# L13g：逆半区的单列转置、谐切线压缩和两列推论

沿用 [L13f](L13f-net-negative-shorter-row.md) 原问题及全部参数。固定 $3/2\le p<2,\ q=p/(p-1),\ K=2/(q-2),\ t=K+1,\ \delta>0$。令真梯度 $V=J_p(C_{\rm orig})$ 两行非零、长度比在 $[\delta,\delta^{-1}]$，余弦 $h$ 充分小。$h=0$ 或两组质量非负时下界已知。按需交换两行，使组 $G$（下行作弱槽）净负、组 $E$（上行作弱槽）净正。**逆半区**指 $a=A/B<1$，即净负落在较长行的弱槽。记
$$
 \sum_G\rho_\ell=-n,\quad p_0=1+n,\quad
 G=G_K(a),\quad Z=aG p_0,\quad
 \rho_j=V_{1j}V_{2j}/(VV^\top)_{12},\quad
 z_j=A V_{1j}/(k V_{2j})\quad(j\in E) .
$$
$M=(VV^\top)^{1/K}=\left(\begin{smallmatrix}A&k\\k&B\end{smallmatrix}\right)$；$G$ 中定义 $z_\ell$ 要交换两行。分组、混合列、配平和正负质量分额均同 L13f §1。分组后允许**任意多负列**，包括在两个组中同时出现；同组配平后从 $E$ 的正列中保留质量 $p_0\pi_j$，$\pi_j>0,\ \sum\pi_j=1$，其余正质量在本组配掉。

**定理。** 存在只依赖 $p,\delta$ 的 $\varepsilon>0$，使 $h\le\varepsilon$ 时，逆半区在以下任一条件下满足原下界 $\|T\|_p\ge\|C_{\rm orig}\|_p$：

1. $Z\le1/(K-1)$。本条**不限制正列斜率**，允许任意多列。也可写成 $1/Z\ge t-2$。例如固定 $p$，由 $n\le a^K/G+O(k^2)$，严格不等式 $aG_K(a)+a^{K+1}<1/(K-1)$ 在任一留有正余量的参数区间内充分。
2. 存在上述保留方式，使所有保留正列 $z_j\ge(1-\varepsilon) Z$。本条无需第一条的行比门槛，但**有**正斜率条件。尤其仅须一条保留正列或保留正列全同斜率时，谐预算自动保证；允许把其它列全部在本组配平。

**推论。** 结合 L13f，任意固定正紧行长比下，充分近正交的**两块列**原下界成立，无真梯度符号限制。确实净负时另一组至多一条混合正列。该推论不依赖将三列问题等价为两列，也不据此解决任意两行表。全部结论无维数、秩和列质量下限；经典证明，未 Lean，不主张首创。

## 1. 正弱槽压到一列的精确不等式

这个引理不含近正交假设。设 $P\succeq0$，$X=P^{K/2}$，$W$ 为任意同阶复矩阵，$F(N)=\operatorname{tr}|N|^q,\ c_0=K/t$。写
$$
 K_X(N)=F(X)/t+c_0 F(N)-\operatorname{tr}P NN^*,\qquad
 \phi_z(N)=z K_X(N)+c_0 F(N)-2\operatorname{Re\,tr}W^*N .
$$
$b_N(L)$ 表示 $F(L)$ 减去在 $N$ 处的一阶切平面。取 $Z>0,\ V_0=1/Z\ge t-2$，令 $N$ 是 $\phi_Z$ 的任一全局极小点。设 $z_j>0,\ \sum\pi_j=1,\ \pi_j>0$。则
$$
 \boxed{\quad \sum_j\pi_j\phi_{z_j}(N_j)
 \ge \phi_Z(N)+\big(V_0-\sum_j\pi_j/z_j\big) Z^2 K_X(N)+\mathcal B,\quad}
 \tag{1}
$$
其中 $N_j$ 任意，且有显式非负余项
$$
 \begin{aligned}
 T_0=(NN^*)^{1/K},\quad H=(1+Z)T_0-ZP\succeq0,\qquad
 T_j=(H+z_jP)/(1+z_j),\quad X_j=T_j^{K/2},\\
 \mathcal B=\sum_j\pi_j\big[(1+z_j)K_{X_j}(N_j)
                      +\|H^{1/2}(N_j-N)\|_2^2\big].
 \end{aligned}
$$
对 $Z$ 位于正紧集，还有
$$
 \sum\pi_j\big[(1+z_j)K_X(N_j)+b_N(N_j)\big]\lesssim
                              \mathcal B+K_X(N). \tag{2}
$$
这里求的是**同一交叉配对 $W$ 下的极小包络**，并非将 $N$ 强行取均值；也不声称该包络对全部 $1/z$ 凸。

**证明。** 目标在无穷远趋正无穷，有限维极小点存在。一阶条件给 $H N=W$。沿 $N$ 的右酉轨道，$\operatorname{Re\,tr}W^*N$ 极大，故 $N^*H N\succeq0$（沿任一秩一反射即可）。若 $u\in\ker N^*$ 为单位向量，取单位 $v\in\ker N$；沿 $N+\epsilon u v^*$ 增量为 $(1+Z)c_0|\epsilon|^q-Z|\epsilon|^2 u^*Pu$，故 $P u=0$。因此 $H$ 在 $\ker N^*$ 为零，在其正交补上半正定。必要时同时补零至方阵。

令 $\mathcal A(T)=\operatorname{tr}T^t/t$，$D_{\mathcal A}(P,T)=\mathcal A(P)-\mathcal A(T)-\operatorname{tr}T^{t-1}(P-T)$。有 $D_{\mathcal A}(P,T_0)=K_X(N)$。对任意 $v>0$ 记
$$
 s=\frac v{1+v},\qquad T(s)=(1-s)P+sH,\qquad
 f(v)=\frac{\mathcal A(P)-(1+v)\mathcal A(T(s))}{v}.
$$
直接通分、用 $HN=W$ 得
$$
 \phi_{z_j}(N_j)=f(1/z_j)-\operatorname{tr}H NN^*
     +(1+z_j)K_{X_j}(N_j)+\|H^{1/2}(N_j-N)\|_2^2.
$$
在 $z_j=Z,N_j=N$ 是 $f(V_0)-\operatorname{tr}H NN^*$。只需 $f$ 在 $V_0$ 的切线为全局下界。

有 $f'(v)=-D(s)/v^2$，其中 $D(s)=D_{\mathcal A}(P,T(s))$。断言
$$
                 sD'(s)\le t D(s). \tag{3}
$$
确实左边等于 $D^2\mathcal A|_{T(s)}[T(s)-P,T(s)-P]$。设 $T=T(s),\ L=T-P$。谱基中的 Hessian 权为 $[x,y]u^K$，不超过 $K(x^{K-1}+y^{K-1})/2$，因 $u^{K-1}$ 凸。于是左边至多 $K\operatorname{tr}T^{K-1}L^2$。而在 $P,T$ 两谱基中
$$
 D_{\mathcal A}(P,T)\ge \frac Kt\operatorname{tr}T^{K-1}(P-T)^2 ,
$$
标量化后正是 $z^t-tz+K\ge K(z-1)^2$，即 $z[z^K-Kz+K-1]\ge0$。零谱按连续性。因此 (3) 不需交换。

故 $D(s)/s^t$ 递减。设 $s_0=V_0/(1+V_0)$，$g(v)=-[v/(1+v)]^K$。由于 $g'(v)=-K s^t/v^2$，
$f(v)-D(s_0)g(v)/(K s_0^t)$ 在 $V_0$ 处取全局最小。$g$ 在 $V_0\ge K-1$ 的切线为全局下界：$g''$ 在 $(K-1)/2$ 从负变正，切线在 $0$ 处的值为 $s_0^K[K/(1+V_0)-1]\le0=g(0)$，故在前段由凹性、后段由凸性成立。这证明所需切线，进而得 (1)。

为证 (2)，先有
$$
 (1+z_j)\|T_j^{t/2}-P^{t/2}\|_2^2
                         \lesssim\|T_0^{t/2}-P^{t/2}\|_2^2 .
$$
用 $T_j-P=\lambda(T_0-P),\ \lambda=(1+Z)/(1+z_j)$。对 $\lambda\le1$，将谱幂差的平方换成等价的 $D_{\mathcal A}(T_j,P)$，在第一自变量用凸性；对 $\lambda>1$，(3) 的同一证明可用于该线段（取 $T_j$ 为末点），给 $D_{\mathcal A}(P,T_j)\le\lambda^tD_{\mathcal A}(P,T_0)$，而 $\lambda\le1+Z$。两向等价由双谱标量的一阶余差比较。于是用
$$
 K_X(N_j)\asymp\|P^{t/2}-(N_j N_j^*)^{t/(2K)}\|_2^2
$$
与平方三角，得 (2) 中的 $K_X$ 界，也有 $\sum\pi_j K_{T_0^{K/2}}(N_j)\lesssim\mathcal B+K_X(N)$。置 $L=N_j-N$，则
$$
 c_0 b_N(N_j)=K_{T_0^{K/2}}(N_j)+\operatorname{tr}T_0 LL^*,\qquad
 \operatorname{tr}T_0 LL^*\le\operatorname{tr}H LL^*+Z\|P-T_0\|_t\|L\|_q^2.
$$
后一误差由 $\|P-T_0\|_t^t\lesssim K_X(N)$ 和 $\|L\|_q^q\lesssim b_N(N_j)$（L08g (3)、L08c (2)）及 Young，以任意小倍 $b_N(N_j)$ 加固定倍 $K_X(N)$ 控制。吸收、求和得 (2)。证毕。

## 2. 单列鞍点在转置下的精确恒等式

回到 (1) 上方的研究问题及 L13f §1。行比在正紧集，$k\asymp h>0$。同组配平后剩余 $G$ 负质量为 $n$，记
$$
 b=a^K,\quad \sigma=nG/b,\quad v=n\sigma,\quad
 \omega=a G_K'(a)/G,\quad v_{\rm act}=\sum\gamma_\ell |z_\ell|.
$$
由 L13f (2) 及 L13d，余下只须处理 $n-v_{\rm act}$ 离零的情形，故 $\sigma\in[c,1-c]$，$v_{\rm act}\ge v-O(k^2)$。先用 $v$。单列主式 $E(C,N,D)$ 指 L13f (3) 只保留一条正列、$z=Z$，其负试探为 $D^*$，暂不对 $D$ 取极大。$P,Q,X,Y,\ell,F,C$ 沿用该稿。先令 $P,Q\succ0$，允许 $C$ 任意，不加对偶阵半正定限制。

设
$$
 \tau=p_0-n/b=1-\sigma(1-a)>0,\qquad \lambda=b\tau^2,\qquad
 \widehat a=1/a,\quad \widehat G=aG/b,\quad
 \widehat p_0=p_0/\tau,\quad\widehat n=n/(b\tau).
$$
有 $\widehat p_0=1+\widehat n$，
$\widehat \sigma=a\sigma/\tau\in(0,1)$，
$1-\widehat\sigma=(1-\sigma)/\tau$，
$\widehat v=\widehat n\widehat\sigma$，
$\widehat Z=G p_0/(b\tau)$，
$\widehat\omega=K-1-\omega$。
帽号主式取 $\widehat P=Q,\ \widehat Q=P,\ \widehat N=N^*,\ \widehat D=D^*$，正列参数恰为 $\widehat Z$。则有
$$
       \boxed{\quad \min_C E(C,N,D)
          =\lambda\min_{\widehat C}\widehat E(\widehat C,N^*,D^*).\quad}
 \tag{4}
$$
这只是**交叉测试块消去后**的恒等式，不将任意多块列直接转置成两块行。

为核对，按 $P,Q$ 的双谱基配平方，左边展开为
$$
 \begin{aligned}
 &(p_0 Z-Kn-\omega)F(X)/t+(1+\omega+Kn+v)F(Y)/t\\
 &\quad +c_0(p_0Z+p_0)F(N)-c_0 n(1-\sigma)F(D)\\
 &\quad-\sum_{x,y}\left[p_0 Z x|N_{xy}|^2+v y|D_{xy}|^2
       +\frac{|p_0 y^{K/2}N_{xy}-n x^{K/2}D_{xy}|^2}{\ell(x,y)}\right].
 \end{aligned}\tag{5}
$$
右边 $\widehat\ell(y,x)=\ell(x,y)$。$F(N),F(D)$ 两系数相同，因 $p_0G(1-a)=1-b\tau$ 和 $\tau(1-\widehat\sigma)=1-\sigma$。平方交叉项相同，$|N|^2,|D|^2$ 的差由 $(y^K-b x^K)/\ell(x,y)=G(y-a x)$ 消去。$F(X)$ 的系数用 $aG-Kb=(1-b)\omega$：两边分子之差为
$\omega[(1-b)p_0^2-1+b\tau^2]+Kn^2-a v=
[\omega(1-a)+Kb/G-a]v=0$。
$F(X),F(Y)$ 分子之和为 $p_0 Z+1+v=(p_0 Z+p_0)-n(1-\sigma)$，已经核对，故 $F(Y)$ 亦相同。证得 (4)。

## 3. 从转置鞍点恢复给定的 $C$

令 $E_*(C,N)=\max_D E(C,N,D)$，最优 $D=D_C$ 由 L13f (4) 唯一确定。$E_*$ 在 $C$ 上是正定二次型加仿射函数族的上确界，故有唯一极小点 $C_*$。$D_C$ 连续（有界集上强制项一致），所以在任意 $C$ 对 $E_*$ 微分可固定 $D_C$：用两个点各自的最优试探夹住差商即可。因而 $D_*=D_{C_*}$ 与 $C_*$ 构成鞍点，且
$$
 \begin{aligned}
 &(C_*)_{xy}=\frac{p_0 y^{K/2} N_{xy}-n x^{K/2}(D_*)_{xy}}{\ell(x,y)},\\
 &E_*(C,N)\ \ge\ E_*(C_*,N)+\sum\ell(x,y)|(C-C_*)_{xy}|^2,\\
 & E_*(C_*,N)=\max_D\min_C E(C,N,D)
      =\lambda \min_{\widehat C}\max_{\widehat D}
                       \widehat E(\widehat C,N^*,\widehat D).
 \end{aligned}\tag{6}
$$
末行用 (4) 和完全相同的帽号鞍点论证。$D_*^*$ 正是帽号鞍点的负试探变量，因为消去 $C$ 后仍对 $D$ 严格凹。

核对帽号式使用 L13f 的前提：$\widehat a\ge1$ 且有固定上界，$\widehat\sigma$ 在 $(0,1)$ 的紧子集内；正支撑只有一列且 $z=\widehat Z$，谐预算为等号。L13f §§2–5 至 (12)、(14) 是对任意给定 $\widehat P,\widehat Q,\widehat C$ 的**主式**估计，只有该稿 (13) 用了测试阵半正定性，在此不用。分裂入口无需 $O(k^2)$ 扰动，不需要帽号变量由某个真实标量表重建。于是帽号鞍点主式非负，并可作同步酉规范，使
$$
 \|P^{t/2}-Q^{t/2}\|_2^2+b_Y(N)+b_X(D_*^*)+K_X(N)
                    \lesssim E_*(C_*,N). \tag{7}
$$
这里用 $b_X(N)=b_X(N^*)$ 及 $b_X,b_Y$ 的准三角。原坐标中可对下行左乘酉、$E$ 组各列右乘逆酉，$Q$ 同步共轭、$N,D,C$ 右乘逆酉，各主槽仍正半定。因而 (7) 可在真实测试中使用。

由 (6) 第一行和 (7)，有
$$
         \|C_*-Q\|_*^2+\|C_*-P\|_*^2\lesssim E_*(C_*,N),
 \qquad \|L\|_*^2=\sum\ell(x,y)|L_{xy}|^2 .
$$
确实在分子将 $N,D_*$ 分别换为 $Y,X$，由 $y^K/\ell\lesssim y,\ x^K/\ell\lesssim x$，代价受 $b_Y(N)+b_X(D_*^*)$ 控制。余下用
$$
 \frac{(p_0 y^K-n x^K-y\ell(x,y))^2}{\ell(x,y)}
                  \lesssim(x^{t/2}-y^{t/2})^2
$$
乘双谱重叠模方求和；这是齐次式在 $x=y$ 二阶消去及轴上有界。$P-Q$ 同理。由 (6) 将 $C_*$ 换回 $C$，再用 L13f §5 对 (4) 的配对（该稿的式号），得
$$
 \begin{aligned}
 \mathcal D&:=\|P^{t/2}-Q^{t/2}\|_2^2+\|C-Q\|_*^2+\|C-P\|_*^2,\\
 &\mathcal D+b_Y(N)+K_X(N)+b_X(D_C^*)+K_Y(D_C^*)
                              \lesssim E_*(C,N).
 \end{aligned}\tag{8}
$$
给定的 $C$ 不需要是主式最优。最终 (8) 对半正定 $P,Q$ 由连续性成立：以 $P+\epsilon I,Q+\epsilon I$ 逼近，$D_C$ 连续，酉群紧。没有要求 $C_*$ 在此极限有界，也没改变真实包罚问题的极小点。

## 4. 多列回代与验收边界

现在固定真实包罚极小点的测试阵 $R$，并用 $D_C^*$ 作所有剩余负试探。令 $\mathcal E$ 是 L13f (3)，暂用 $v$。在第一条条件下取 §1 的 $W=CY$，则 (1) 给
$$
 \mathcal E\ge E_*(C,N)+p_0\mathcal B-O(k^2)K_X(N)
                  \ \gtrsim\ E_*(C,N)+\mathcal B,
$$
其中 $O(k^2)$ 只来自 L13f (2) 第一式，吸收用 (8)。$N$ 是 $\phi_Z$ 的极小点，故与任一实际正形状无须相等。由 (2)、(8) 及一阶余差准三角，
$$
 \mathcal D + b_X(D_C^*)+K_Y(D_C^*)+
           \sum\pi_j[z_j K_X(N_j)+b_Y(N_j)]\lesssim\mathcal E .
 \tag{9}
$$

第二条条件下，仍取**同一个** $\phi_Z$ 极小点 $N$，只使用 §1 的配方而不用切线。将所有 $z_j$ 暂换为 $Z$，记此时的非负余项为 $\mathcal B_0$。有
$$
 \mathcal E=E_*(C,N)+p_0\mathcal B_0+p_0\sum\pi_j(z_j-Z)K_X(N_j).
$$
在全部 $z_j=Z$ 的情形，(2) 的证明对任意正紧 $Z$ 成立，因为 $H\succeq0$ 的证明及余差比较均不依赖切线条件。故上式末项的负部分绝对值至多
$C\varepsilon[\mathcal B_0+K_X(N)]$。由 (8) 取 $\varepsilon$ 足够小即可吸收，还保留 $\sum\pi_j(z_j-Z)_+ K_X(N_j)$ 的控制。再次使用同一规范的 (2)、(8)，便有 (9)。

最后，真实 $R\succeq0$ 使 L08g (9) 的 $k^{t-2}\|C-Q\|_t^t\lesssim\mathcal E$ 成立。恢复 $v_{\rm act}$ 至多损失 $O(k^2)K_Y(D_C^*)$。以 (9) 代替 L13f (11)、(12)、(14) 的相应估计，L13f 最后一段对配平余项、主槽配对及 $\Omega$ 的吸收完全相同，故原下界成立。只保留一条正列或所有保留正列同斜率时，L13f (2) 给 $1/z_j\le(1+O(k^2))/Z$，正是第二条条件。

**未覆盖的部分。** 仅凭谐预算不能断定每条 $z_j\ge(1-\varepsilon)Z$；(1) 的证明也没有把 $V_0\ge t-2$ 降到任意正数。故当净负落在长行、$Z>1/(K-1)$ 且保留正斜率有显著分散时，仍须新的论证。
