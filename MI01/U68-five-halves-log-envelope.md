# U68：五半次迹切线与半幂到五分之二幂的传递

**主结论。** 设 $A\succeq0$ 是有限维两行分解上的矩阵，$H\succ0$ 是二阶阵，$H_{12}\ne0$，$P$ 表示相应的行投影。给定 $q>0$，置
$$
 \mathcal W_j(X)=\operatorname{tr}PX^j(I-P)X^{q-j},\quad
 \Delta_j=\mathcal W_j(A)-\mathcal W_j(H),\quad
 \rho=\lambda_{\min}(H)/\lambda_{\max}(H).
$$
假设两端的 $\operatorname{tr}X^q,\operatorname{tr}PX^q$ 分别相同，且标量最大谱点的两行权都不低于 $\rho^{q/2}/(1+\rho^{q/2})$。则
$$
                     \Delta_{q/2}\ge0\ \Longrightarrow\
                     \Delta_{2q/5}\ge0 ,                              \tag{1}
$$
严格号也传递。特别在 [U63](U63-cancelled-mass-half-power.md) 适用的严格上界最坏点，$q=5$ 时在此权域得到 $\Delta_2>0$。本稿是经典证明，无数值证书、未 Lean。不排除一般两列或小权情形。

证明的非整数步是下面独立的迹不等式。它代替 [U64](U64-cubic-row-transfer.md) 中依赖三次展开的消元。

## 1. 以标量表为切点的五半次迹不等式

令 $z=5/2$，并写
$$
 Y=\begin{pmatrix}B&X\\X^*&D\end{pmatrix}\succeq0,\qquad
 Y_0=\begin{pmatrix}b&\sqrt k\\\sqrt k&d\end{pmatrix},\qquad
                 b,d>0,\quad0<k<bd .
$$
这里 $k$ 是标量非对角元的**平方**。令
$$
 W(Y)=\operatorname{tr}P Y(I-P)Y^{z-1},\quad
 h=\sqrt{bd-k},\quad l=\sqrt{b+d+2h},\quad M=l^2-h,\quad
 \tau=z\,\frac{2l^2 M}{2l^2 M-k}>z .
$$
存在 $\alpha_b,\alpha_d>0$，使对任意这样的 $Y$（不限尺寸）有
$$
 \boxed{\quad
    \operatorname{tr}Y^z-\tau W(Y)
          \ge\alpha_b\operatorname{tr}B^z+\alpha_d\operatorname{tr}D^z
 \quad}                                                               \tag{2}
$$
在 $Y_0$ 取等。以下先证有取等的实系数，再在 §4 验正号。

$W(Y_0)=k(l-h/l)$，因为 $\sqrt{Y_0}=(Y_0+hI)/l$。固定 $b,d$ 时，
$$
 \partial_k\operatorname{tr}Y_0^z=z(l-h/l),\qquad
 \partial_k W(Y_0)=l-h/l-k/(2l^3).
$$
因此 $\tau$ 是两导数之比。以下固定 $\tau$，记 $\epsilon=\tau/z-1>0$。

## 2. 迹对数、两侧切线与一维因子

记 $a=z-2=1/2$，$c_z>0$ 为下式的归一常数：
$$
 x^z=c_z\int_0^\infty v^{z-1}
 \left[\log(1+x/v)-x/v+x^2/(2v^2)\right]dv .
$$
此式由齐次性及括号的正性、三阶零点得到。设
$$
 K_v=(v+B)^{-1/2} X(v+D)^{-1/2},\quad
 T=K_v K_v^*,\quad T'=K_v^*K_v,\quad
 \Phi(u)=\log(1-u)+(1+\epsilon)u/(1-u).
$$
由 Schur 补，$0\preceq T\prec I$，$T'$ 同。用块行列式公式，并对 $X\mapsto yX$ 在 $y=1$ 求导（迹幂导数为 $2z W$），得
$$
 \operatorname{tr}Y^z-\tau W(Y)-\operatorname{tr}B^z-\operatorname{tr}D^z
 =
 c_z\int_0^\infty v^{z-1}
       \left[-\epsilon\|X\|_2^2/v^2+\operatorname{tr}\Phi(T)\right]dv.
                                                                    \tag{3}
$$
下标 $2$ 为 Hilbert–Schmidt 范数。只需自左求导。零端由
$I-T\succeq v(v+B)^{-1}$（对 $D+v$ 取 Schur 补，原表半正定），得逆至多 $O(v^{-1})$，对数为 $O(1+|\log v|)$，$v^{-2}$ 项也可积；对 $0\le y\le1$ 界不变。无穷端 $T=XX^*/v^2+O(v^{-3})$，保留一次抵消后余 $O(v^{-3})$，微分同样成立。这处理奇异 $Y$，不用给原表添正质量。一般 $\Phi''(u)=(1+2\epsilon+u)/(1-u)^3$，故全区间 $0\le u<1$ 凸的精确条件为 $\epsilon\ge-1/2$；此处严格凸。

令
$$
 \theta(v)=\frac{k}{(v+b)(v+d)},\quad
 j(v)=\Phi'(\theta(v))-\epsilon
     =\frac{\theta(v)[1+\epsilon(2-\theta(v))]}{(1-\theta(v))^2}>0 ,
 \qquad
 L=c_z\int_0^\infty v^{z-1}
   [\theta(v)\Phi'(\theta(v))-\Phi(\theta(v))]\,dv .
$$
$L$ 有限，因 $\theta(0)<1$，无穷端括号 $O(v^{-4})$。取 $B,D$ 的正交谱基，谱值分别为 $b_i,d_j$（下标 $j$ 与函数 $j(v)$ 区分）。零谱行或列由 $Y\succeq0$ 使对应的 $X$ 元为零，故可先删去。对 $\operatorname{tr}\Phi(T)$ 在对角逐项取标量 Jensen，再于 $\theta(v b/b_i)$ 作下切；同理对等值的 $\operatorname{tr}\Phi(T')$ 于 $\theta(v d/d_j)$ 下切。按 $\lambda:1-\lambda$ 合并，$0\le\lambda\le1$。两类切线的常数项积分为
$$
 -\frac{\lambda L}{b^z}\operatorname{tr}B^z
       -\frac{(1-\lambda)L}{d^z}\operatorname{tr}D^z .
$$
剩余是各 $|X_{ij}|^2$ 乘
$$
 c_z\int_0^\infty v^{z-1}
 \left[\frac{\epsilon+\lambda j(v b/b_i)+(1-\lambda)j(vd/d_j)}
 {(v+b_i)(v+d_j)}-\frac{\epsilon}{v^2}\right]\,dv .                 \tag{4}
$$
保留 $\epsilon$ 处的抵消，积分两端皆收敛。若证 (4) 非负，即得 (2)，系数为 $1-\lambda L/b^z,\ 1-(1-\lambda)L/d^z$。标量点两切线均取等，且当 $(b_i,d_j)=(b,d)$ 时 (4) 恰为零：这是 (3) 在标量点对 $k$ 的偏导，固定 $\tau$，已在 §1 核准（正定邻域中求导同样合法）。

## 3. 用单调似然比消去整条正半轴

由齐次性 (4) 只需考察 $(b_i,d_j)=(b,dR)$，其中 $R>0$。定义
$$
 I(R)=\frac{\displaystyle\int_0^\infty
 v^{a-1}\left[1-\frac{v^2}{(v+b)(v+dR)}\right]dv}
 {\displaystyle\int_0^\infty
 v^{a-1}\left[1-\frac{v^2}{(v+b)(v+d)}\right]dv}.
$$
以 $v^{a+1}j(v)/((v+b)(v+d))$ 归一化为概率 $\mu$，设
$$
 g=\frac d{v+d},\qquad f=\frac b{v+b},\qquad
 U(R)=\mathbb E_\mu\frac1{1+(R-1)g},\quad
 V(R)=R^a\mathbb E_\mu\frac1{1+(R^{-1}-1)f}.
$$
第二项的换元是 $v\mapsto Rv$。由 (4) 在 $R=1$ 的等号，(4) 非负等价于
$$
                 \lambda U(R)+(1-\lambda)V(R)\ge I(R).              \tag{5}
$$
令 $m=I'(1)$；有 $0<m<a$，前者直接微分，后者由交换 $b,d$ 后 $I(R)=R^a I_{\rm swap}(1/R)$ 得。取
$$
 \lambda=\frac{a-m+\mathbb E f}{a+\mathbb E f+\mathbb E g}\in(0,1).
$$
恰为使 (5) 于 $1$ 相切的权。于是只须
$$
 \frac{I(R)-U(R)}{m+\mathbb E g}
                \le\frac{V(R)-I(R)}{a-m+\mathbb E f}.               \tag{6}
$$

**移去 $j$ 的附加权。** 以 $j_0(v)=1/((v+b)(v+d))$ 代入概率定义，记为 $\mu_0$。由于 $j(v)/j_0(v)$ 递减（$\Phi'$ 严格凸，或由公式直接求导），$\mu$ 比 $\mu_0$ 偏向小 $v$。下证从 $\mu_0$ 换到 $\mu$，(6) 左边不增、右边不减。令 $y=R-1$，把
$$
 \frac{v^{a+1}}{(v+b)(v+d)^2}\,dv
$$
归一化为 $\pi$。直接相减，$I(R)-1=y m\,\mathbb E_\pi(1+yg)^{-1}$。故 (6) 左边是
$$
       \mathbb E_{\frac{m\pi+g\mu}{m+\mathbb E_\mu g}}
                    \frac{y}{1+yg}.                                 \tag{7}
$$
被积函数对 $v$ 非减，包含 $y<0$ 的情形。概率 $g\mu_0/\mathbb E_{\mu_0}g$ 相对于 $\pi$ 的密度比正比于 $j_0$，而 $g\mu/\mathbb E_{\mu}g$ 相对于前者的密度比正比于 $j/j_0$，都递减；且 $\mathbb E_\mu g\ge\mathbb E_{\mu_0}g$。朝小 $v$ 的组分因此期望更低、混合权更大，得左边不增。这里的似然比比较只需对相反单调的两函数用非正协方差。右边恰是交换 $b,d$、置 $R\mapsto1/R$ 后的左边乘 $-R^a$，故不减。

**剩余的纯有理恒等式。** 只须为 $\mu_0$ 验 (5)，其中 $\lambda$ 也按 $\mu_0$ 重取。置 $u=\sqrt b,\ w=\sqrt d,\ x=\sqrt R$。直接积分得
$$
 \begin{aligned}
 U_0&=\frac{(u+w)[u(1+x)+2wx]}{(u+wx)^2(1+x)},\\
 V_0&=\frac{x^3(u+w)[w(1+x)+2u]}{(u+wx)^2(1+x)},\\
 I&=\frac{(u+w)(u^2+uwx+w^2x^2)}{(u+wx)(u^2+uw+w^2)},\\
 \lambda_0&=\frac{u(5u^2+7uw+3w^2)}{5(u+w)(u^2+uw+w^2)} .
 \end{aligned}
$$
例如 $I$ 的分子积分为 $\pi(u^2+uwx+w^2x^2)/(u+wx)$，而 $U_0$ 用
$$
 \int_0^\infty\frac{v^{3/2}\,dv}{(v+u^2)^2(v+w^2)(v+y^2)}
 =\frac{\pi[u(w+y)+2wy]}{2(u+w)^2(u+y)^2(w+y)} .
$$
后式可将 $\int v^{3/2}/((v+u^2)(v+w^2)(v+y^2))\,dv
=\pi(uw+uy+wy)/((u+w)(u+y)(w+y))$ 对 $u^2$ 取负导数；三因子式由 $v=t^2$ 后部分分式即得，重合用连续性。$\lambda_0$ 由在 $x=1$ 相切求得。最后
$$
 \lambda_0 U_0+(1-\lambda_0)V_0-I
 =\frac{uw(x-1)^2[6u^2x+2u^2+3uwx^2+13uwx+3uw+2w^2x^2+6w^2x]}
       {5(u+wx)^2(1+x)(u^2+uw+w^2)}\ge0 .
$$
这证得 (6)、(5)、(4)，因而 (2) 成立，且标量参考精确取等。

## 4. 切面系数和消元后的严格号

记 $m_b=(Y_0^{z-1})_{11}=(bM-h^2)/l$，$m_d$ 交换 $b,d$。式 (2) 在标量正定内点取等，故固定 $\tau,\alpha_b,\alpha_d$ 分别对标量 $b,d$ 求导，得到
$$
 \alpha_b b^{z-1}=m_b-\frac{\tau}{z}\partial_b W(Y_0),\qquad
 \partial_b W(Y_0)=\frac{k(l^2+h+d)}{2l^3}.
$$
代入并用 $k=bd-h^2$ 即
$$
 \alpha_b b^{z-1}=
 \frac{l[2b^3+2b^2d+4b^2h+3bdh+2bh^2-h^3]}{2l^2M-k}>0 ,
$$
因为 $h^2<bd$。另一侧同理。还需
$$
             \frac{\alpha_b z b^{z-1}}{m_b}
                  +\frac{\alpha_d z d^{z-1}}{m_d}>\tau .             \tag{8}
$$
事实上左减右除以 $\tau$ 为
$$
 \begin{aligned}
 &1-\frac{k}{l^2M}-\frac{\partial_b W(Y_0)}{m_b}
                    -\frac{\partial_d W(Y_0)}{m_d}\\
 &\quad =
 \frac{h[3bd(b+d)^2+9bd(b+d)h-(b-d)^2h^2-3(b+d)h^3]}
      {2M(bM-h^2)(dM-h^2)}>0 ,
 \end{aligned}
$$
仍用 $h^2<bd$。

## 5. 回到半幂比较

取 $Y=A^{2q/5},\ Y_0=H^{2q/5}$，标量端换相位后可用 §1 的形式。两端作同一整体缩放使 $Y_0$ 的谱为 $1,t$，$0<t=\rho^{2q/5}<1$，所以 $h=\sqrt t$。以下各阶的总次均为 $Y$ 的 $z=5/2$ 次，恢复原尺度不改变结论。置
$$
 D_b=b^z-\operatorname{tr}B^z,\qquad D_d=d^z-\operatorname{tr}D^z,
 \qquad \delta=\Delta_{2q/5},\quad \epsilon_*=\Delta_{q/2}.
$$
由 (2) 及总质量相等，
$$
                 \alpha_b D_b+\alpha_d D_d\ge\tau\delta .             \tag{9}
$$

在 $B$ 的谱基取各向量相对于 $Y$ 的谱分布 $\nu_i$；标量参考为 $\nu_*=\omega\delta_1+(1-\omega)\delta_t$，$\omega$ 是第一行在 $1$ 的权。记 $m_j(\nu)=\int x^j d\nu$；此处 $b=m_1(\nu_*),\ m_b=m_{z-1}(\nu_*)$，以实数指数 $z-1$ 区分 §4 的符号。直接有
$$
 \sum_i m_z(\nu_i)=m_z(\nu_*),\quad
 \sum_i (m_1 m_{z-1})(\nu_i)=b m_b-\delta,\quad
 \sum_i m_1(\nu_i)^z=b^z-D_b .
$$
由对角平方和不超过全平方和，
$$
 \sum_i m_{z/2}(\nu_i)^2\le\operatorname{tr}(P Y^{z/2}P)^2
                          =m_{z/2}(\nu_*)^2-\epsilon_* .
$$

取常数 $A_0,A_1,A_2,A_3$，使
$$
 \Pi(x)=2m_{z/2}(\nu_*)x^{z/2}
                 -A_0-A_1x-A_2x^{z-1}-A_3x^z
$$
在 $t,1$ 双切零。四元系统唯一可解，由四项实指数和不能有四个实根（令 $x=e^v$）。五项余式有四个正根按重数计，故系数严格交替，$A_0,A_3<0,\ A_1,A_2>0$，余式在 $[0,\infty)$ 非负。由 $x\mapsto t/x$ 与乘 $x^z/t^{z/2}$ 保持双切及非整项系数不变，唯一性给 $A_1/A_2=t^{z/2-1}=\sqrt h$。

令
$$
 \lambda_b=A_2/b,\qquad
 G_b=\frac{A_2 m_b/b-A_1}{z b^{z-1}}
     =\lambda_b\frac{m_b-\sqrt h\, b}{z b^{z-1}} .
$$
对概率分布置
$$
 E(\nu)=m_{z/2}^2-\lambda_b m_1m_{z-1}+G_b m_1^z-A_3m_z .
$$
在 $m_1=b$ 上它凸，参考处变分加常数为 $\Pi$。由同比伸缩得 $z E(\nu_*)=\int x\Pi'(x)d\nu_*=0$，于是切平面给 $E\ge0$，按齐次性恢复任意非零分布，全零分布直接成立。对各行基向量相加并减去参考等式得
$$
          \lambda_b\delta-G_b D_b\ge\epsilon_*,
     \qquad
          \lambda_d\delta-G_d D_d\ge\epsilon_* .                     \tag{10}
$$
第二式为另一行，参数用该行分布重取。

$G_b\ge0$ 等价于
$$
 \omega+(1-\omega)t^{3/2}\ge
         t^{1/4}(\omega+(1-\omega)t)
 \quad\Longleftrightarrow\quad
 \omega\ge\frac{t^{5/4}}{1+t^{5/4}}=\frac{\rho^{q/2}}{1+\rho^{q/2}}.
$$
所以两行的 $G_i$ 非负。若其中一个为零，其 (10) 直接给 (1) 及严格传递。否则由 (9)–(10)
$$
 \left(\sum_{i=b,d}\alpha_i\lambda_i/G_i-\tau\right)\delta
 \ge\left(\sum_{i=b,d}\alpha_i/G_i\right)\epsilon_* .
$$
这里求和按两行计（即使 $b=d$）。因 $\lambda_i/G_i=z i^{z-1}/(m_i-\sqrt h\,i)>z i^{z-1}/m_i$，(8) 保证左边系数严格正。主结论得证。

## 6. $q=5$ 两列失配的直接后果

设 $p=5/2$ 是原上界指数，取 [G04](G04-global-extremal-pencils.md) 的严格上界全局最坏点，$A,H$ 如 [U66 §1](U66-coupled-spectral-Hessian.md)（无须先有两列）。此时两行 $q$ 次质量已配平。由 [U05](U05-cross-gap.md) 和 U63 有 $\Delta_1>0,\ \Delta_{5/2}>0$。若**行**端最大谱点两权满足上述条件，则 $\Delta_2>0$；用 [L19](L19-two-channel-support.md) 的恒等式 $L_5=2W_1+2W_2$，得到
$$
           \mathcal D_5(A)-\mathcal D_5(H)>2\Delta_1 .
$$
特别三条独立标量列外积由 U04 排除；若有逐格正的两列实现，则 [U07 (1)](U07-two-column-curvature.md) 给
$$
                             |m_L|>1
$$
（$m_L$ 为 [U61 (2)](U61-large-row-mismatch.md) 的左失配）。这里不需要任何列角条件。若两行输出上限相同，按 U03 压缩后转置仍为全局最坏点，则**列**端两权满足相同门槛时另有 $|m_R|>1$；同时断言两式才须两端各满足条件。本文未从失配严格下界推出两列全域矛盾。
