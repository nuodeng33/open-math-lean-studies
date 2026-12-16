# U70：消三次项的行势与未对准三角测试（五次谱）

**结论。** 在 [G04](G04-global-extremal-pencils.md) 的全局上界极值问题中取 $p=5/2,\ q=5,\ s=5/4$。两行输出各有固定的有限维数上限，允许任意有限列数和相容的复矩形块。若最大范数比 $\gamma>1$，则任何两列实现的
$$
 H=(C_p(T)C_p(T)^\top)^{1/4}\qquad\text{必有}\qquad
 \frac{\lambda_{\min}(H)}{\lambda_{\max}(H)}<\frac{29}{50}.
$$
这是对严格**全局极值**的限制，不是只在某个标量谱窗内任取输入即可直接使用的范数上界，也不排低谱的两列。经典推导和[精确多项式证书](check_U70.py)，未 Lean。

## 1. 约定

沿用 [U69](U69-two-angle-Schur-loss.md) 的 $V=(a_j;b_j)_{j=1,2}$、正的接触损失 $d_j$、$A=(TT^*/\gamma)^{1/4}$、$\delta=d_1+d_2>0$、$\delta_2$、$D_i,R_i,S_i,U_i$。四格为正且 $\det V>0$（可交换列）。实正数整体缩放，使
$$
 \operatorname{spec} H=\{1,t\},\quad \tfrac{29}{50}\le t<1,\quad
 H=\begin{pmatrix}h&g\\g&l\end{pmatrix},\quad
 A=\begin{pmatrix}B&Z\\ Z^*&D\end{pmatrix},\qquad
 VV^\top=H^4=\begin{pmatrix}u&g M\\g M&v\end{pmatrix}.
$$
其中 $g>0,\ M=(1+t)(1+t^2)$。本稿改用 $w\in(0,1)$ 表示 $H$ 第一轴在 $1$ 的谱权；
$h=w+(1-w)t,\ l=1+t-h,\ k=g^2=(1-t)^2w(1-w),\ m_i=w+(1-w)t^i,\ u=m_4,\ v=1+t^4-u$。

由 [R17 §1](R17-fifth-mixed-moments.md) 的上界应用，不需要三射线即有 $\delta_2>0$：短行若 $c\ge1$ 用 U68，否则 $\sqrt{t}>19/25$ 故 R17 的 $\tau<0$。于是 [U07](U07-two-column-curvature.md) 或 U69 (6) 右下角给 $|g_{\rm mis}|>gM$。同时反转行列会反转 $g_{\rm mis}$，故可取
$$
                 \det V\,(V^{-1}\partial(H^5)[P]V^{-\top})_{12}
                   =g_{\rm mis}>gM,\qquad P=\operatorname{diag}(1,0).
 \tag{1}
$$
另外由 U69 (1) 的半正定行列式（同 [U56 §1](U56-all-spectrum-conditional-exclusion.md)），
$$
 d_j\le a_j b_j(\sqrt{hl}-g)/2,\qquad
 \delta\le\tfrac14(1-t^4)(\sqrt{hl}-g)<1/4 .
 \tag{2}
$$

## 2. 四次下切只保留常数、一次、二次和四次

此节证明存在 $1/5\le\eta\le4/5$ 满足
$$
 R_1=\operatorname{tr} B^3ZZ^*-h^3g^2
       \ \le\ \eta D_1,\qquad D_1=h^5-\operatorname{tr}B^5 .
 \tag{3}
$$
**不假设 $D_1$ 非负**。取第一行的 $B$ 谱基，正本征值记为 $h L_i$，对应单位向量在 $A$ 上的谱分布为 $\nu_i$。零本征向量在 $A$ 上只见零，故可删。置 $\nu_*=w\delta_1+(1-w)\delta_t$（这里的 $\delta_x$ 是点质量），$\widetilde\nu_i$ 为 $\nu_i$ 在 $x\mapsto x/L_i$ 下的像，记
$$
                 \Psi(f)=\sum_i L_i^5\int f\,d\widetilde\nu_i-\int f\,d\nu_* .
$$

按 [U57 §2](U57-paired-Schur-potentials.md) 的有限行伸缩推导，换成 $A^4,\ s=5/4$，用势
$$
 V_c(\nu)=\int_0^\infty \lambda^{1/4}
       [cK_\nu-\log(1+cK_\nu)]\,d\lambda,\qquad
 K_\nu=\int z^4/(\lambda+z^4)\,d\nu(z),\qquad -1<c<0 .
$$
具体地，在两侧对 $A^4,H^4$ 同施第一行因子 $\sqrt{1+c}$ 的合同，由全局性及 $c=0$ 取等，其 $s$ 次迹满足上界且一次项相等。相减后用行列式引理、在上述**任意固定**行基下用对角 Jensen，得 $\sum_i V_c(\nu_i)\le V_c(\nu_*)$。势对谱点五次齐次，对概率权凸。积分在零端由 $1+cK_\nu\ge1+c>0$ 控制，无穷端括号及权的一阶变分均为 $O(\lambda^{-2})$；谱点在正紧集内的一阶变分也满足同一尾界。

选 $b=17t/25$，并取 $t<a<1$ 使
$$
 w=\frac{(1-a^4)(1-b^4)}{(1-t^4)(1-(17a/25)^4)},\qquad c=(17a/25)^4-1.
$$
右侧在 $a=t,1$ 处分别为 $1,0$，故必有。于是 $K_{\nu_*}/(1+cK_{\nu_*})=(u\lambda+t^4)/[(\lambda+a^4)(\lambda+b^4)]$。两残数均正，比例为
$$
 \alpha:\beta=(1-a^4)(a^4-t^4):(1-b^4)(t^4-b^4).
$$
由分式相减，$\int_0^\infty \lambda^{1/4}z^4/[(\lambda+j^4)(\lambda+z^4)]\,d\lambda$ 是与 $j$ 无关的正常数乘 $z^4/[(z+j)(z^2+j^2)]$。故乘势以正常数得到 $\mathcal V$，可使其在 $\nu_*$ 处的变分恰为
$$
 f(z)=\frac{\alpha z^4}{(z+a)(z^2+a^2)}
             +\frac{\beta z^4}{(z+b)(z^2+b^2)} .
$$
对 $\nu_*$ 的两点同时伸缩求导得 $5\mathcal V(\nu_*)=\int z f'(z)\,d\nu_*$。对 $\widetilde\nu_i$ 在 $\nu_*$ 处取凸切并乘 $L_i^5$ 求和，故
$$
                \Psi(f)\le \Psi(1)\int [f-z f'/5]\,d\nu_* .           \tag{4}
$$

取 $P_0(z)=b_0+b_1z+b_2' z^2+b_4 z^4$ 在 $t,1$ 处匹配 $f,f'$（撇号 $b_2'$ 区别于 $V$ 的槽）。唯一性由 $P_0'(1)+P_0'(t)-2[P_0(1)-P_0(t)]/(1-t)=2(1+t)(1-t)^2 b_4$ 给出。附证书第一盒验证
$$
 f\ge P_0\quad (z\ge0),\quad b_2'>0,\quad b_4\le0,\qquad
 \frac15\le\eta=1+\frac{b_1h-3 b_2'm_2-b_4u}{5 b_2'h^2}\le\frac45 .
 \tag{5}
$$
故 (4) 也对 $P_0$ 成立。当前 $\Psi(1)=-D_1/h^5,\ \Psi(z)=-D_1/h^4,\ \Psi(z^2)=(R_1-D_1)/h^3,\ \Psi(z^4)=-\delta/h$；末式用 U69 第一行五次质量及 $\delta$ 的定义。得 $R_1\le \eta D_1+b_4h^2\delta/b_2'$，证毕。

## 3. 实际归一化下的五次下界

置 $Y=A/\gamma,\ \mu=\gamma^{-5},\ \zeta=1-\mu>0$。令
$$
 E_1=h^5-\operatorname{tr}Y_{11}^5=\mu D_1+\zeta h^5,\qquad
 E_2=l^5-\operatorname{tr}Y_{22}^5=\mu D_2+\zeta l^5.
$$
全局支撑的纯轴测试给 $E_i\ge0$（任意纯轴形状均可添加作一列）。由 U69 (1) 及 Hölder，$l-d_2/b_2^2\le(l^5-E_2)^{1/5}$，故 $E_2\le5l^4d_2/b_2^2$。

对 $x=1+y>1$，令 $D_x=\sqrt xP+I-P,\ R_x=D_x R D_x,\ \Gamma_R(x)=\operatorname{tr}R_x^5$，$F(x)=\Gamma_H(x)-\Gamma_Y(x)$。由 U69 (5) 计词后按 $y$ 收集，
$$
 \frac{\Gamma_H(x)-\Gamma_A(x)}{5y^2}
 =x(\delta+\delta_2)+\frac y5\big[x(x+3)D_1-D_2-5xR_1\big].
$$
用 (3) 并保留 $\mu,\zeta$，得
$$
 \frac{F(x)}{5y^2}
 \ge\mu x\delta+\frac y5[x(x+3-5\eta)E_1-E_2]
       +\frac{\zeta}{5y^2}[\Gamma_H(x)-y^3(x(x+3-5\eta)h^5-l^5)].
$$
末方括号除以 $xy^2$，由 $\Gamma_H(x)\ge x^5h^5+l^5$ 及 $\eta\ge1/5$，至少为
$$
 (y+6+4/y+1/y^2)h^5+(1-1/y+1/y^2)l^5
 \ge 10h^5+3l^5/4>5/4 .
$$
最后一步在 $h,l\ge29/50,\ h+l\ge79/50$ 下成立：压低总和至 $79/50$，在该线段左端 $h=29/50,l=1$ 已严格成立，沿线导数为正。再用 (2) 及 $x+3-5\eta>0$，得
$$
                    F(x)/(5y^2)>x\delta-y E_2/5.                    \tag{6}
$$

## 4. 不必精确对准的三角上界

写 $J=g a_1/b_1>u/M$（$u/(gM)$ 是两列比值的严格加权平均），
$$
 d=xh+l,\quad M_x=d(d^2-2xt),\quad
 P_x=xh M_x-xt(d^2-xt)=(H_x^4)_{11},\quad J_x=P_x/M_x .
$$
标量 $H_x^4$ 的 Cholesky 下三角因子为
$$
 L=\begin{pmatrix}\alpha_0&0\\\beta_0&\tau_0\end{pmatrix},\qquad
 \alpha_0=\sqrt{P_x},\quad \beta_0=\sqrt x g M_x/\alpha_0,\quad
 \tau_0^2=(xt)^4/P_x .
$$
按 [U49 §4](U49-upper-near-three.md) 构造相同三角测试 $\mathcal L$，第一列沿用原始第一列两槽各自归一为 $p$ 范数一的形状，再分别乘 $\alpha_0,\beta_0$；第二列是 $(0;\tau_0(Y_{22}/l)^2)$。普通三角上界及沿末格 $p$ 次质量的凹切给
$$
 \|\mathcal L\|_p^p\le\Gamma_H(x)-\tau_0^2 E_2/l^4=:B_x .
$$
该三角上界见 [L08 §1](L08-triangular-stability.md)，U49 §4 的推导对当前固定 $p$ 适用，且该步未用对准。U69 (1) 给
$$
 \operatorname{tr}Y_x\mathcal L\mathcal L^*
 = B_x-d_1(\sqrt x\alpha_0/a_1-\beta_0/b_1)^2 .
$$
由迹 Young，$\Gamma_Y(x)\ge 5\operatorname{tr}Y_x\mathcal L\mathcal L^*-4\|\mathcal L\|_p^p$。于是
$$
              F(x)\le \tau_0^2 E_2/l^4+
                    5d_1\,\frac{xP_x}{a_1^2}(1-J/J_x)^2 .           \tag{7}
$$
与 (6)、$E_2\le5l^4d_2/b_2^2$ 对照，只要对同一个 $x=1+y>1$ 有
$$
        P_x(1-J/J_x)^2\le y^2 a_1^2,\qquad
        y l^4+\frac{(xt)^4}{P_x y^2}\le x b_2^2                     \tag{8}
$$
即可矛盾。第一条在未对准时保留真实第一列损失，而非用两列总损失代替。

## 5. 二次失配式与统一选点

设
$$
 \rho=k/(hl),\quad y_0=1/(1+5\rho),\quad x_0=1+y_0,\quad
 J_m=\tfrac34 J_{x_0},\qquad
 J_p=J_{x_0}\left(1-\frac{8y_0 t^4}{16t^4+vP_{x_0}}\right).
$$
记 $\partial(H^5)[P]=\left(\begin{smallmatrix}p_{11}&g p_{12}\\g p_{12}&p_{22}\end{smallmatrix}\right)$，由 $\sum_{i=0}^4 H^i P H^{4-i}$ 直接得证书中的三个多项式。放
$$
 \begin{aligned}
 X&=v(p_{12}-M)-p_{22}M,\qquad Y_0=2kM^2-p_{11}v+p_{22}u,\qquad
 Z_0=k[p_{11}M-(p_{12}+M)u],\\
 Q(z)&=X z^2+Y_0z+Z_0,\qquad N(z)=v z^2-2kMz+ku .
 \end{aligned}
$$
第二列比值 $g a_2/b_2=k(JM-u)/(Jv-kM)$，分母因 $uv-kM^2=t^4$ 及 $J>u/M$ 为正。代入 (1)、消去第二列比值后恰为 $Q(J)>0$。按 $VV^\top=H^4$ 也有
$$
               a_1^2=t^4 J^2/N(J),\qquad b_2^2=v-k t^4/N(J).
$$

附证书第二盒给
$$
 \begin{gathered}
 X\ge0,\quad Q(u/M)<0,\quad Q(J_p)\le0,\quad J_m\ge u/M,\\
 v-k t^4/N(J_m)\ \ge\
       \max\left\{l^4,\ \frac{y_0l^4+(x_0t)^4/(P_{x_0}y_0^2)}{x_0}\right\}.
 \tag{9}
 \end{gathered}
$$
注意 $N(z)>0$ 对全实数成立，且在 $z\ge u/M$ 严增。因 $Q$ 凸，必有 $J>J_p$。又 $vP_{x_0}\ge v x_0^4 h^4\ge t^4 x_0^4$，由于 $v\ge l^4,\ hl\ge t$。用 $x_0^4\ge16+32(y_0-1)$ 得 $J_p\ge J_m$，故 $b_2^2$ 不小于 (9) 的右侧。

若 $J\le J_{x_0}$，就取 $x=x_0$。由算术几何均值及 $J>J_p$，
$$
 0\le 1-J/J_{x_0}\le \frac{8y_0 t^4}{16t^4+vP_{x_0}}
 \le\frac{y_0 t^2}{\sqrt{vP_{x_0}}}.
$$
而 $a_1^2\ge t^4/v$，故 (8) 皆成立。若 $J>J_{x_0}$，由 $J_x\to\infty$ 和连续性取 $x>x_0$ 使 $J_x=J$。第一条自动成立。为第二条，设 $T(y)=(xt)^4/(P_x y^2)$。$y\ge1$ 时用 $P_x\ge x^4 h^4$ 得 $T(y)\le l^4$。在 $y_0\le y\le1$ 则 $(\log T)'=4/x-P_x'/P_x-2/y<0$，因 $P_x$ 是 $x$ 的非常数非负系数多项式。因此 $(yl^4+T(y))/x=l^4+(T(y)-l^4)/x$ 恒受 (9) 右侧控制。两种情况均矛盾。

## 6. 两个闭方盒的精确复查

运行 `python3 -IB check_U70.py`（需 SymPy，开启断言）。两盒均取 $29/50\le t\le1$；包含 $t=1$ 仅为清分母后多项式延拓，**不用**重谱处的接触假设。

* 第一盒令 $a=t+(1-t)z,\ 0\le z\le1$（程序内部第二变量名 `w` 在此表示 $z$），$b=17t/25$。用 $M(1-(17a/25)^4)$ 作权 $w$ 的正分母，消去 $1-t$。令 $d(z')=(z'+a)((z')^2+a^2)(z'+b)((z')^2+b^2)$，将 $P_0$ 乘 $2(1+t)d(1)^2d(t)^2$，按 §2 末所给唯一性算式精确重建四个系数。直接多项式长除验证 $d(z')(f(z')-P_0(z'))$ 除以 $(z'-1)^2(z'-t)^2$ 余零，商的七个系数全非负。再检 $b_2',-b_4$ 及 (5) 中 $\eta$ 的两个清分母界。
* 第二盒直接用 $0\le w\le1$。置 $F_0=hl+5k,\ L=2hl+5k$，程序中 `R3,P` 分别是 $F_0^3 M_{x_0},F_0^4 P_{x_0}$。按 (9) 作六个多项式检验，末两式各消去公共因子 $k>0$。不使用近似求根。
* 两盒使用有理系数，清正整数分母后在单位正方形上用张量 Bernstein 基。代码先按 $t=29/50+(21/50)y$ 展开（乘 $50^{2n}$，$n$ 为原 $t$ 次数），再逐轴将次数 $m$ 的普通幂系数 $c_i$ 换成 $j!(m-j)!\sum_{i\le j}\binom{m-i}{j-i}c_i$（Bernstein 系数乘 $m!$）。非负即过，否则交替按坐标中点二分，de Casteljau 全程乘公分母 $2^m$。共 17 个多项式、19 个叶盒。对 $b_2'$ 和 $-Q(u/M)$ 另查无需分盒且左边 $t=29/50$ 至少一系数为正，故在 $29/50\le t<1$ 及第二变量开区间内严格正。
