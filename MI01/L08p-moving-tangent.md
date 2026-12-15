# L08p：移动非标量切点与 Schur 幂预算的二维检验

**用途。** 这是 [L13f](L13f-net-negative-shorter-row.md) 式 (8) 所需非交换比较的另一条路线，不要求两正算子交换。这里先写适用于实参数的**充分条件**；[L08p-a](L08pa-quartic-certificate.md) 单独证明 $K=3$ 附近满足条件；[L08p-b](L08pb-signed-stability.md) 再从留有余量的比较回到真实近正交下界。下述不是全部 $K$ 或全部行比的无条件标量定理。经典证明，未 Lean。

## 1. 单变量验收条件

取 $K\ge2,\ t=K+1,\ \theta=1/t,\ \eta=1-\theta$，参数 $a>0,\ 0\le\sigma\le1$。用连续值定义
$$
 G=G_K(a)=\frac{1-a^K}{1-a},\quad \omega=aG_K'(a)/G,\quad b=a^K,
 \quad g=G+\sigma b,\quad h=1+ag,\quad u=a^{-t},\quad z=\frac h{ag}.
$$
记
$$
 W_*=G(1+\omega)+(K+\sigma)\sigma b,\quad
 w=\frac{W_*}{g h},\quad \rho=\frac{\sigma(1-\sigma)b}{g h},\quad
 d=\frac{\sigma\sqrt b}g .
$$
对 $0<y<\infty$，设
$$
 j=u y^t,\quad R=R(j)=\frac{1-j}{1-j^\eta},\quad
 D=D(j)=\frac{R(j)-1}{j^{\eta/2}},\quad S=1-\rho+w(y^t-1).
$$
约定 $R(1)=1/\eta,\ R(0)=1,\ D(0)=0$。取指数 $0<r<1$，记
$$
 d_r(y)=d\, y^{rK/2},\qquad
 B(S)=\frac{(S^\theta-1)(S-1)}{S-1-t(S^\theta-1)},\quad B(1)=2/K .
$$
检验下列对称阵在变量 $(\psi,\psi-\xi)$ 中的系数（交叉元为 $-M$）：
$$
 \begin{aligned}
 L &= z(1+B(S))-R,\\
 M &= z-R+d_r D,\\
 N &= z[1+\theta(S-1)-\eta\rho y^{rt}]-(1+d_r^2)R+2d_rD .
 \end{aligned}\tag{1}
$$
确切地说，阵为 $\left(\begin{smallmatrix}N&-M\\-M&L\end{smallmatrix}\right)$。**充分条件**为参数在紧集内，$S(0)>0$，且
$$
 \frac{N}{(1-y)^2(1+y)^{t-2}}>0,\qquad
 \frac{NL-M^2}{(1-y)^2(1+y)^{t-1}}>0
 \tag{2}
$$
在 $0\le y\le\infty$ 都成立，包括 $y=1$ 的二阶值和无穷端极限。紧集内 $r$ 可随参数连续变化，须离开 $0,1$。

## 2. 目标算子式与 Schur 权

以下在 $0<\sigma<1$ 证明算子式；标量验证时可以含两个端点。设 $J,V\succ0$ 为同阶有限 Hermitian 矩阵，$c=(1-\sigma)/\sigma$，定义
$$
 \mathcal W=J+cJ^{\eta/2}V^\theta J^{\eta/2},\quad
 h_0(J)=(R(J)-I)^{-1},\quad y=(J/u)^\theta .
$$
沿用 $S=S(y)$ 等函数演算，标量常数按需乘单位阵。取非标量切点 $T=u(J/u)^r$。在 $J$ 的谱基，以如下相关矩阵作逐项 Schur 乘法，记其映射为 $\Xi$：
$$
       \Xi_{ij}=\frac{(T_i T_j)^{\eta/2}}{\theta}
             \frac{T_i^\theta-T_j^\theta}{T_i-T_j}.
 \tag{3}
$$
对 $x^\theta$ 使用 $x^\theta=\int_0^\infty x/(x+\lambda)\,d\mu$，
$d\mu=(\sin\pi\theta/\pi)\lambda^{\theta-1}d\lambda$。差商核是
$\int\lambda/((T_i+\lambda)(T_j+\lambda))\,d\mu$，故 (3) 半正定且对角为一。它只依赖于 $J_i/J_j$。$\Xi$ 保正、保迹、保单位，固定 $J$ 的函数；可写成对角 Kraus 算子的和。特别地，若 $J=(Q/(ax))^t$，该映射与另一侧谱参数 $x$ **无关**。这是可以在整块矩阵上统一选择它的原因。

**命题。** 在 (2) 下，可取统一充分小的 $e>0$，令
$$
 S_1=S+\frac{\rho}u\big[(1-e)\Xi(V)+e(tJ^{\eta/2}V^\theta J^{\eta/2}-KJ)\big].
 \tag{4}
$$
则 $S_1\succ0$，并有与维数无关的常数 $c_*>0$ 使
$$
 \boxed{\quad z S_1^\theta-I
 \ \succeq\ (h_0(J)+\mathcal W^{-1})^{-1}
        +c_*\frac{(S_1^\theta-I)^2}{S_1^\theta+I} .\quad}
 \tag{5}
$$
注意 $w-Ke\rho>0$，故 $S_1$ 正定。式 (4) 的 $e$ 项不是可以随意丢掉的误差：后续用它保留一个迹 Jensen 余量。

证明先写出右侧的并联和。由 $(A^{-1}+B^{-1})^{-1}=A-A(A+B)^{-1}A$ 与
$J^{-\eta}(R(J)-I)+J^\theta=R(J)$，
$$
 I+(h_0(J)+\mathcal W^{-1})^{-1}
       =R(J)-D(J)(R(J)+cV^\theta)^{-1}D(J).
 \tag{6}
$$
逆矩阵中的两个算子不可交换；(6) 是对 $R(J)-I+\mathcal W$ 先用 $J^{-\eta/2}$ 两侧合同的结果。

## 3. 保留二次余量的投影公式

置 $g_0(v)=(v^\theta-1)/(v-1)$，定义
$$
 F(v)=v^\theta-1+\frac2K\big(g_0(v)/\theta-1\big),
 \qquad f_e(v)=v^\theta-eF(v).
$$
在 $X=v^\theta$ 下，$g_0=1/G_t(X)$。它关于 $X>0$ 严格凸：二阶导为
$$
 \frac{t X^{t-2}\{(t-1)-(t+1)X+(t+1)X^t-(t-1)X^{t+1}\}}{(1-X^t)^3}.
$$
花括号在 $1$ 消失，其导数为 $(t+1)(-1+tX^{t-1}-(t-1)X^t)$，除 $1$ 外严格负；在 $1$ 用展开，$1/G_t(X)$ 的二次系数为 $(t^2-1)/(12t)>0$。所以 $F(v)$ 在 $1$ 有二阶零点，别处严格正（在 $0$ 等于一），无穷远与 $X$ 等价。特别
$$
       F(v)\gtrsim (v^\theta-1)^2/(v^\theta+1).
$$
因而只须以 $f_e$ 代替左侧的幂、去掉 (5) 的末项来证明。

有
$$
 f_e(v)=-e+\int_0^\infty\frac{v}{v+\lambda}\,d\mu_e,\qquad
 d\mu_e=\left(1-e+\frac{2e}{\eta(1+\lambda)}\right)d\mu .
$$
这由 $1-g_0(v)=\int v/((v+\lambda)(1+\lambda))\,d\mu$ 直接得到。$f_e(1)=1,\ f'_e(1)=\theta$。记
$$
 g_e(s)=\frac{f_e(s)-1}{s-1}=\int\frac{\lambda\,d\mu_e}{(s+\lambda)(1+\lambda)},\quad
 b_e(s)=\frac{\theta-g_e(s)}{s-1}
 =\int\frac{\lambda\,d\mu_e}{(s+\lambda)(1+\lambda)^2}>0,\quad
 B_e(s)=\theta\,g_e(s)/b_e(s) .
$$
有 $B_0=B$。对任意列向量 $\xi$，令
$$
 u_\lambda=\lambda(S_1+\lambda I)^{-1}\xi,\qquad
 \psi=\theta^{-1}\int u_\lambda\,\frac{d\mu_e}{1+\lambda}.
$$
则
$$
 \begin{aligned}
 \xi^* f_e(S_1)\xi
 &=-e\|\xi\|^2+\int\left[\|\xi-u_\lambda\|^2+
                              u_\lambda^*S_1 u_\lambda/\lambda\right]d\mu_e,\\
 \int u_\lambda^* H u_\lambda\,\frac{d\mu_e}\lambda
 &\ge\theta\psi^*H\psi \qquad(H\succeq0).
 \end{aligned}\tag{7}
$$
第一式逐谱可验，第二式是 Cauchy–Schwarz，用 $\int\lambda(1+\lambda)^{-2}d\mu_e=\theta$。

先保留 (4) 的 $S-e K\rho J/u=:S'$，对其余正项用 (7)。用 $S'$ 而非 $S$ 会改变 $B_e$ 的自变量。对含 $S'$ 的积分，围绕 $\lambda(S'+\lambda I)^{-1}\xi$ 配方，再以 $\int u_\lambda/(1+\lambda)\,d\mu_e=\theta\psi$ 作一次 Cauchy–Schwarz，得到下界
$$
 \begin{aligned}
 &\xi^* f_e(S')\xi+
     \|b_e(S')^{-1/2}(\theta\psi-g_e(S')\xi)\|^2\\
 &\quad=\|\xi\|^2+\theta\psi^*(S'-I)\psi+
                           \|B_e(S')^{1/2}(\xi-\psi)\|^2 .
 \end{aligned}\tag{8}
$$
具体地，配方余量是 $\int\|(I+S'/\lambda)^{1/2}(u_\lambda-\lambda(S'+\lambda I)^{-1}\xi)\|^2d\mu_e$。在 $S'$ 的谱基逐坐标用权 $(1+s/\lambda)^{-1}(1+\lambda)^{-2}$，积分正好 $b_e(s)$。末行用
$f_e+g_e^2/b_e=1+B_e,\ \theta^2/b_e=B_e+\theta(s-1)$。以上在固定有限维均收敛；积分下限附近 $u_\lambda=O(\lambda)$，无穷端 $u_\lambda=\xi+O(1/\lambda)$。

## 4. 两次选取逆矩阵的试探向量

从幂的积分与逆映射的切平面不等式（亦可直接配方）有
$$
 V^\theta\preceq \eta T^\theta+\theta T^{-\eta/2}\Xi(V)T^{-\eta/2}.
 \tag{9}
$$
这是在 $T$ 处的算子凹切线；由 (3)，第二项正是导数作用于 $V$。对 (6) 中的正逆项使用
$$
 \xi^*D(R+cV^\theta)^{-1}D\xi
     \ \ge\ 2\operatorname{Re}\xi^*D A\psi
                  -\psi^*A(R+cV^\theta)A\psi
 \qquad(A=A^*),
$$
其中 $R=R(J),\ D=D(J)$。取两次下界的凸组合：

* 权 $1-e$ 取 $A=d_r=d(T/u)^{\eta/2}$，在最后负项用 (9)；
* 权 $e$ 取 $A=d_1=d(J/u)^{\eta/2}$，**不**对 $V^\theta$ 作切线。

用 $cd^2 u^\theta=z\rho$。第一份的 $\Xi(V)$ 负项为
$-(1-e)z\rho\theta\,\psi^*\Xi(V)\psi/u$，第二份的 $V^\theta$ 负项为
$-e z\rho\,\psi^*J^{\eta/2}V^\theta J^{\eta/2}\psi/u$。
两者都由 $z$ 倍 (7) 对 (4) 中两份正项给出的下界**精确抵消**。第一份另有 $-(1-e)z\rho\eta y^{rt}$，第二份相应的系数来自 (8) 中
$z\theta(S'-S)=-e z\rho\eta y^t$，均作用于 $\psi$。

综上，对 $z f_e(S_1)-R+D(R+cV^\theta)^{-1}D$ 的二次型逐谱取下界。写
$\overline d=(1-e)d_r+e d_1,\ \overline{d^2}=(1-e)d_r^2+e d_1^2$，
$\overline b=(1-e)y^{rt}+e y^t$，得到
$$
 z|\xi|^2+z B_e(S')|\xi-\psi|^2+
 z[\theta(S-1)-\rho\eta\overline b]|\psi|^2
 -R|\xi|^2-\overline{d^2} R|\psi|^2
 +2D\overline d\operatorname{Re}\overline\xi\psi .
 \tag{10}
$$
这里只在**抵消后**才用 $J$ 的谱基，没有把 $V$ 当作对角。将 (10) 用 $(\psi,\xi-\psi)$ 书写，得到阵 $\left(\begin{smallmatrix}N_e&M_e\\M_e&L_e\end{smallmatrix}\right)$，其中 $N_e,M_e,L_e$ 为 (1) 分别把 $d_r,d_r^2,y^{rt},B(S)$ 换成 $\overline d,\overline{d^2},\overline b,B_e(S')$ 的结果。

## 5. 紧化和端点

先说清 (1) 的坐标：按 (10) 直接代 $\xi=\psi+v$，在 $(\psi,v)$ 中交叉元是 $+M_e$；等价地在 $(\psi,\psi-\xi)$ 中是 $-M_e$。正定性只读取 $N_e,L_e,N_e L_e-M_e^2$。

对 $e=0$，(2) 保证 (10) 非负。现证明可取一致的 $e>0$。在 $y=1$ 处，$M_e=N_e=N'_e=0$ 恒成立。这里
$$
 R(u)=1+\frac1{a G},\qquad D(u)=\frac{\sqrt b}{aG},\qquad
 z=R(u)-dD(u),\qquad dD(u)-d^2 R(u)=z\rho .
$$
$N'_e$ 中的试探导数和 $\overline b'$ 由末式恰抵消（$K=t\eta$）。余项用
$$
 t u R'(u)=\frac{1+\omega}{aG},\quad
 t u D'(u)=(1+\omega-K/2)D(u),\quad
 z w=(1+d^2)t u R'(u)-2d\,t u D'(u).
$$
最后一式由 $(1+\omega)(1-b)+Kb=G$ 展开。因 $L_e$ 连续，(2) 的两比值在 $1$ 联合连续。末端 $y=0$ 时 $r>0$，$D(0)=0$；$S'$ 保持正。无穷端有
$$
 \frac{R}{y}\to a^{-1},\qquad D=O(y^{1-K/2}),\qquad
 \frac{B_e(S')}{y}\to (1-e)(w-e K\rho)^\theta .
$$
末式由 $g_e(s)\sim(1-e)s^{\theta-1},\ b_e(s)\sim\theta/s$，在紧参数集上一致。于是 $L_e/(1+y),\ M_e/(1+y),\ N_e/(1+y)^t$ 连续延至无穷端，且 $M_e^2/(1+y)^{t+1}\to0$。这里 $r$ 离一，另一次试探的指数恰为一，没有取越过一的指数。由 (2) 与紧性，小 $e>0$ 时两个归一化比值仍严格正，在 $y=1$ 亦得半正定。故 (10) 非负。由 (6) 与 $F$ 的下界得到 (5)，证毕。

**边界。** 本文只以 (2) 为前提；未把 $r=1/K$ 当作所有 $K$ 可行。留在 (4) 中的 $e$ 项、在 (8) 中实际使用 $S'$，以及 $V^\theta$ 的第二次不作切线的精确抵消，均用于后续的稳定性，不能删去后声称直接获得真实表比较。
