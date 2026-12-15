# L08：三角表的定量亏量及跨尺度的四槽尖锐支撑

**定理。** 固定 $2<q<4$，$p=q/(q-1)$；写
$$
 F(R)=\operatorname{tr}|R|^q,\qquad J_q(R)=(RR^*)^{q/2-1}R .
$$
存在只依赖 $q$ 的 $\varepsilon_q,c_q>0$，使对
$$
 V_t=\begin{pmatrix}a&1\\ t&d\end{pmatrix},
 \qquad 0<a,d\le1,\quad 0<t\le\varepsilon_q ad,\qquad
 \Lambda_{ij}=\frac{J_q(V_t)_{ij}}{(V_t)_{ij}^{q-1}},
$$
四权均正，且对**所有**相容有限复矩形四块表 $T,W$，
$$
 \boxed{
 F(T)\le\sum_{ij}\Lambda_{ij} F(T_{ij}),\qquad
 \|W\|_p^p\ge\sum_{ij}\Lambda_{ij}^{\,1-p}\|W_{ij}\|_p^p .
 }\tag{1}
$$
常数尖锐。这里近三角的是**定权表**，不是待测块表。将实际块范数表经行列交换、齐次归一化后取作 $V_t$，得到该扇区的两列上界。两相邻槽 $a,d$ 可分别或同时趋零，无谱隙、秩、尺寸限制。若最大槽为任意 $b$，尺度条件是对角两槽 $a,d$ 和对面槽 $t$ 满足 $bt\le\varepsilon_q ad$。本结果不覆盖所有尺度；对偶权支撑并不自动是任意实梯度符号表的低指数比较。

**精细形式。** 补零至四个同阶方块后，用行、列分块酉变换化为
$$
 T_t=\begin{pmatrix}aX&Y\\tN&dZ\end{pmatrix},\qquad X,Y,Z\succeq0,
$$
不要求 $N$ 正，也不作任何范数归一化。可先使 $Y$ 正，再用第一块列和第二块行分别使 $X,Z$ 正；奇异情形极分解可补成酉阵。记
$$
 \mathcal B(R,H)=F(R+H)-F(R)-q\operatorname{Re\,tr}J_q(R)^*H,
 \quad B_X=\mathcal B(Y,X-Y)
$$
以及同义的 $B_Z,B_N$。则上界的亏量满足
$$
 \Psi_t=\sum_{ij}\Lambda_{ij}F((T_t)_{ij})-F(T_t)
 \ \ge\ c_q\,[a^2 B_X+d^2 B_Z+tad B_N].\tag{2}
$$
因此上界取等仅限上述变换后 $V_t\otimes Y$，且这些表确实取等。$t=0$ 时只考虑左下块为零，删掉该权及相应亏量，结论仍成立。

以下给出自足的经典证明。它使用 Schur 行列式、联合凸的对数势和相对 Hessian，不需要两维等距嵌入、标量幂凹性或低指数的 Signed comparison。定性零槽已有相关先行结果（见末节），这里不作首创声明，亦未 Lean。

## 1. 三角表：不可交换的两个边际同时取切平面

置 $s=q/2,\ \beta=s-1\in(0,1)$。对 $x\ge0$，由换元有
$$
 x^s=k_s\int_0^\infty u^{s-1}\big[x/u-\log(1+x/u)\big]\,du
$$
（$k_s$ 是 $x=1$ 的积分的倒数，$1<s<2$ 保证收敛）。取
$$
 P=uI+a^2 X^2,\qquad Q=uI+d^2 Z^2 .
$$
左上角 Schur 消元，利用 $I-a^2 X P^{-1}X=uP^{-1}$，得到
$$
 \det(I+T_0^*T_0/u)=
 \det(P/u)\det(Q/u)\det(I+u Q^{-1}Y P^{-1}Y).
$$
最后一因子正实。故
$$
 F(T_0)=a^q F(X)+d^q F(Z)
 +k_s\int_0^\infty u^{s-1}\left[\operatorname{tr}(Y^2)/u-f_u(P,Q)\right]du,
 \quad f_u(P,Q)=\log\det(I+uQ^{-1}Y P^{-1}Y). \tag{3}
$$

**联合凸性。** 固定 $Y,u$。$f_u$ 分别随 $P,Q$ 的 Loewner 序递减：将行列式写成正合同形式，必要时用 $\det(I+AB)=\det(I+BA)$。在任意两对正定端点之间，分别取几何插值，即对 $P$ 用
$$
 P(z)=P(0)^{1/2}(P(0)^{-1/2}P(1)P(0)^{-1/2})^zP(0)^{1/2}
     =L\operatorname{diag}(e^{p_i z})L^*,
 \quad 0\le z\le1 ,
$$
对 $Q$ 同样用 $M,q_j$。于是 $f_u=\log\det(I+K(z)^*K(z))$，其中
$$
 K(z)=\operatorname{diag}(e^{-p_i z/2}) L^{-1}\sqrt u\,Y M^{-*}
          \operatorname{diag}(e^{-q_j z/2}) .
$$
Cauchy–Binet 将行列式展开为所有方形子式的模平方之和（含空子式 $1$），即非负系数的指数和。取对数后沿 $z$ 凸。几何插值各自不超过算术插值，这是逐谱应用 $x^z\le1-z+zx$；再用上述递减性便得**普通联合凸性**。这一步没有令 $P,Q,Y$ 同时对角化。

只在切点 $P_0=uI+a^2Y^2,\ Q_0=uI+d^2Y^2$ 三者可交换。置
$$
 M_u=uY^2(P_0 Q_0)^{-1},\qquad C_u=M_u(I+M_u)^{-1}.
$$
由对数行列式微分和迹循环性，
$$
 D f_u|_0[\Delta P,\Delta Q]
  =-\operatorname{tr} C_u(P_0^{-1}\Delta P+Q_0^{-1}\Delta Q).
$$
在 (3) 中代入切平面。对 $Y$ 的正特征值 $y$ 用 $u=y^2 v$，零特征值的导数项为零，得
$$
\begin{aligned}
 F(T_0)\ \le\ & F(V_0)F(Y)+a^q(F(X)-F(Y))+d^q(F(Z)-F(Y))\\
 &+g_a\big(\operatorname{tr}Y^{q-2}X^2-F(Y)\big)
  +g_d\big(\operatorname{tr}Y^{q-2}Z^2-F(Y)\big),\\
 g_a=\ & k_s a^2\int_0^\infty v^{s-1}
 \frac{v}{(v+a^2)(v+d^2)+v}\frac{dv}{v+a^2},\qquad g_d=g_a(d,a).
\end{aligned}\tag{4}
$$
积分收敛；仅取 $1\le v\le2$ 即有 $g_a\gtrsim a^2,\ g_d\gtrsim d^2$。下文 $\lesssim,\gtrsim,\asymp$ 均只允许依赖 $q$。

记 $j_{ij}(t)=J_q(V_t)_{ij}$。在 (4) 取标量 $Y=Z=1$，两侧在 $X=1$ 取等，微分得 $a j_{11}(0)=a^q+2g_a/q$，同理 $d j_{22}(0)=d^q+2g_d/q$。再用 $\sum_{ij}(V_0)_{ij}j_{ij}(0)=F(V_0)$，即得
$$
 \Psi_0\ge g_a D_X+g_d D_Z,\qquad
 D_X=\tfrac2q F(X)+(1-\tfrac2q)F(Y)-\operatorname{tr}Y^{q-2}X^2 .\tag{5}
$$
这里 $\Psi_0$ 按前述三槽定义。对 $X,Y$ 两个谱基按重叠系数的模平方展开，$D_X$ 与 $B_X/q$ 分别是
$$
 h_\alpha(u,v)=\alpha u+(1-\alpha)v-u^\alpha v^{1-\alpha}
$$
在 $\alpha=2/q,1/q$ 的加权和，$u=x^q,v=y^q$。在 $u+v=1$ 上两函数仅在 $u=v$ 消失，且均二阶消失，故由齐次性 $D_X\asymp B_X$，同理 $D_Z\asymp B_Z$。于是
$$
 \Psi_0\gtrsim D:=a^2 B_X+d^2 B_Z .\tag{6}
$$

## 2. 无谱隙的二次量比较

对任意 $R,H$ 写
$$
 e_R(H)=\operatorname{tr}|R|^{q-2}H^*H
       +\operatorname{tr}|R^*|^{q-2}HH^* .
$$
本节证明
$$
\begin{aligned}
 e_R(H)+F(H)&\lesssim\mathcal B(R,H),\\
 e_{R+B}(H)&\lesssim e_R(H)+F(B)+F(H),\\
 0\le D^2 F_R[H,H]&\lesssim e_R(H).
\end{aligned}\tag{7}
$$
这些估计允许任意尺寸和失秩。

第一式：对右 Gram 迹幂用凸性，
$$
 F(R+H)-F(R)\ge s\operatorname{tr}(R^*R)^\beta(R^*H+H^*R+H^*H).
$$
减去一次项并对左 Gram 也做一次即得 $e_R(H)$ 的界。另有
$$
 F(R+H/2)+F(H/2)\le[F(R)+F(R+H)]/2 .
$$
这是对中点和半差的右 Gram 先用正阵迹 $s$ 次幂的超可加性，再用凸性；超可加性由沿正方向积分及 $x^\beta$ 算子单调得到。对左边中点项再用 $F$ 的切平面，便有 $\mathcal B(R,H)\ge2^{1-q}F(H)$。

第二式所需的分数幂估计可直接证明。若 $P,Q\succeq0$，则
$$
 0\preceq(P+Q)^\beta-P^\beta\prec_w Q^\beta,\tag{8}
$$
其中 $\prec_w$ 表示降序特征值前 $k$ 项之和逐个不超过右边。的确，
$$
 P^\beta=k_\beta\int_0^\infty\lambda^{\beta-1}
     [I-\lambda(P+\lambda I)^{-1}]\,d\lambda,\qquad k_\beta=\sin(\pi\beta)/\pi.
$$
这也给出以上所用的算子单调性。令 $M=\lambda(P+\lambda I)^{-1}\preceq I$，
$Z=M^{1/2}Q M^{1/2}$，被积函数之差为
$M^{1/2} Z(Z+\lambda I)^{-1} M^{1/2}$。每个降序特征值都不超过 $Q(Q+\lambda I)^{-1}$ 的相应特征值：正阵压缩 $C^*AC$ 在 $\|C\|_\infty\le1$ 时逐个特征值不增（考察 $A^{1/2}CC^*A^{1/2}$），再用标量单调。对任意秩 $k$ 正交投影取迹、积分并取最大即得 (8)。故 (8) 左侧差的 Schatten $q/(q-2)$ 范数不超过 $Q^\beta$ 的相应范数（对递减非负对偶权分部求和）。结合
$(R+B)^*(R+B)\preceq2(R^*R+B^*B)$、Hölder 和 Young，增加的配对量至多常数乘 $\|B\|_q^{q-2}\|H\|_q^2\lesssim F(B)+F(H)$；左 Gram 同理。

第三式和稍后的相对比较共用以下公式。置
$$
 P=R^*R,\quad S_\lambda=(P+\lambda I)^{-1},\qquad E=R^*H+H^*R,\qquad
 \mathcal I_P(E)=\int_0^\infty\lambda^\beta
        \|S_\lambda^{1/2} E S_\lambda^{1/2}\|_2^2\,d\lambda .
$$
则
$$
 \frac1q D^2F_R[H,H]=\operatorname{tr}P^\beta H^*H+
        \frac{k_\beta}{2}\mathcal I_P(E),\qquad
 \mathcal I_P(R^*K+K^*R)\lesssim\operatorname{tr}|R^*|^{2\beta}K K^* .\tag{9}
$$
第一式对可逆方阵用上面的积分微分即可。一般情形，$F$ 为实 $C^2$：用 Hermitian dilation $\left(\begin{smallmatrix}0&R\\R^*&0\end{smallmatrix}\right)$ 对 $|x|^q$ 取迹的一半，迹函数的 Hessian 在谱基中由一阶导数的差商乘对应矩阵分量模平方而得。此式对多项式直接成立，在有界谱区间用多项式一致逼近二阶导数后积分两次即推广到 $C^2$。在 $R$ 的奇异基取正奇异值逼近，(9) 的积分系数为 $(x^\beta-y^\beta)/(k_\beta(x-y))$，$x,y$ 是奇异值的平方；当两者同时趋零时，系数至多 $k_\beta^{-1}\max(x,y)^{\beta-1}$，乘相应 $|E_{ij}|^2$ 后趋零。故 (9) 第一式延拓至奇异情形。第二式由
$$
 \|S_\lambda^{1/2} R^*K S_\lambda^{1/2}\|_2^2
 \le \lambda^{-1}\operatorname{tr}R S_\lambda R^* K K^*
$$
及积分公式立得。这也完成了 (7)。

## 3. 只在相对行变换上比较 Hessian

若 $L=I+\tau L'$，$\|L'\|_\infty\le2$ 且 $0<\tau\le1/8$，写 $C=L^*L=I+\tau M$。则
$$
 |D^2F_{LR}[LH,LH]-D^2F_R[H,H]|
 \lesssim\tau \,[e_R(H)+e_R(MH)].\tag{10}
$$
事实上 $\|M\|_\infty$ 一致有界，$C$ 在 $(1-2\tau)^2 I$ 与 $(1+2\tau)^2 I$ 之间。置 $Q=R^*CR$，$P=R^*R$。由算子单调性，(9) 的首项夹在原值的 $(1\pm2\tau)^{2+2\beta}$ 倍间。又对相同的自伴 $E'$，$\mathcal I_Q(E')$ 夹在 $\mathcal I_P(E')$ 的 $(1+2\tau)^{-4}$ 与 $(1-2\tau)^{-4}$ 倍间：这是比较 $(Q+\lambda I)^{-1},(P+\lambda I)^{-1}$ 后对两个 Hilbert–Schmidt 范数作合同估计。具体地若 $0<B\le b A$，则
$\|B^{1/2}E' B^{1/2}\|_2\le b\|A^{1/2}E'A^{1/2}\|_2$，因 $\|B^{1/2}A^{-1/2}\|_\infty\le\sqrt b$。最后
$$
 E'=R^*CH+H^*CR=E+\tau[R^*MH+(MH)^*R].
$$
用 $\mathcal I_P^{1/2}$ 的三角不等式和 (9) 的第二式，得 (10)。这里 $M$ 必须留在右端；没有把 $|R^*|$ 与行变换交换。

## 4. 精确消掉所有线性项，再打开第四槽

置
$$
 \tau=t/(ad),\quad A_t=V_t\otimes Y,\quad
 H=\operatorname{diag}(a(X-Y),d(Z-Y)),\quad
 G=\begin{pmatrix}0&0\\N-Y&0\end{pmatrix},
 \quad E_*=(ad)^2 B_N .
$$
则 $T_t=A_t+H+\tau adG$。因 $J_q(A_t)=J_q(V_t)\otimes Y^{q-1}$，各块加权差中的一次项精确抵消：
$$
 \Psi_t=a j_{11}(t) B_X+d j_{22}(t) B_Z+t j_{21}(t)B_N
               -\mathcal B(A_t,H+\tau ad G). \tag{11}
$$
这对任意 $X,Y,Z,N$ 的尺度成立。标量 $2\times2$ 阵 $V_t$ 落在有界集，$J_q$ 为 $C^1$，故 $|j_{ij}(t)-j_{ij}(0)|\lesssim t$。因此前两项相对 $t=0$ 的变动不超过常数乘
$t(aB_X+dB_Z)\le\tau D$。又 $S=V_t V_t^*$ 的非对角元为 $at+d$，特征值在 $[0,4]$ 内。$S^\beta$ 的非对角元正是此元乘 $x^\beta$ 在两个特征值间的差商，故不小于 $\beta4^{\beta-1}d$。从而 $j_{21}(t)\gtrsim ad$，四个 $j_{ij}(t)$ 均正，第三项至少是 $\tau E_*$ 的固定正常数倍。

以下证明
$$
 |\mathcal B(A_t,H+\tau adG)-\mathcal B(A_0,H)|
 \lesssim \tau\,[D+\sqrt{D E_*}+\tau E_*]. \tag{12}
$$
用 $\mathcal N(K)=F(K)+e_{I_2\otimes Y}(K)$。由 (7)、$q>2$ 和 $a,d\le1$，
$$
 \mathcal N(H)\lesssim D,\qquad \mathcal N(adG)\lesssim E_* .
$$
有界的标量 $2\times2$ 块行变换（张量恒等）保持这些上界至常数倍，因与 $I_2\otimes Y$ 可交换；又因 $V_t$ 算子范数有界，$e_{A_t}(K)\lesssim\mathcal N(K)$。$\mathcal N(K_1+K_2)\lesssim\mathcal N(K_1)+\mathcal N(K_2)$，对 $0\le z\le1$ 有 $\mathcal N(zK)\le z^2\mathcal N(K)$。

**第一步。** 取
$$
 L=(V_t V_0^{-1})\otimes I
   =I+\tau L',\qquad L'=\begin{pmatrix}0&0\\d&-1\end{pmatrix}\otimes I .
$$
这正是选择相对参数 $\tau$ 的原因；$L'$ 的界在 $a,d$ 趋零时依旧有效。$A_t=LA_0$，且 $M=(L^*L-I)/\tau$ 也是有界标量块算子。对 $R=A_0+uH$、$0\le u\le1$，由 (7) 的第二式有 $e_R(H)+e_R(MH)\lesssim D$。故 (10) 乘 $1-u$ 积分给
$$
 |\mathcal B(A_t,LH)-\mathcal B(A_0,H)|\lesssim\tau D . \tag{13}
$$

**第二步。** 令 $K=adG-L'H$，$H_u=LH+u\tau K$，于是 $H_1=H+\tau ad G$。有
$$
 \mathcal N(K)\lesssim D+E_*,\qquad \mathcal N(H_u)\lesssim D+\tau^2 E_* .
$$
在 $R=A_t+vH_u$，$0\le u,v\le1$，由 (7) 得
$$
 D^2F_R[H_u,H_u]\lesssim D+\tau^2 E_*,
 \qquad D^2F_R[K,K]\lesssim D+E_* .
$$
先沿 $u$ 积分 $\mathcal B(A_t,H_u)$ 的导数，再沿 $v$ 展开梯度差，得
$$
 \mathcal B(A_t,H_1)-\mathcal B(A_t,H_0)
    =\tau\int_0^1\!\int_0^1 D^2F_{A_t+vH_u}[H_u,K]\,dv\,du.
$$
半正定 Hessian 的 Cauchy–Schwarz 将右边绝对值控制在
$O_q(\tau\sqrt{(D+\tau^2 E_*)(D+E_*)})$。与 (13) 合并便是 (12)。

最后由 (6)、(11)、(12)，存在 $c,C>0$ 只依赖 $q$，使
$$
 \Psi_t\ge c(D+\tau E_*)-C\tau[D+\sqrt{DE_*}+\tau E_*].
$$
因 $\tau\sqrt{DE_*}\le(\sqrt\tau/2)(D+\tau E_*)$，取充分小的 $\varepsilon_q\le1/8$ 即证 (2)，包括 $Y$ 或其他块为零。由 (7)，每项 $B$ 消失当且仅当其方向为零。

## 5. 对偶及边界

对四个正权，逐块 Schatten 对偶与标量 Hölder 给
$$
 \sup_{\sum\Lambda_{ij}F(T_{ij})\le1}
     \operatorname{Re\,tr} W^*T
   =\left(\sum\Lambda_{ij}^{1-p}\|W_{ij}\|_p^p\right)^{1/p}.
$$
由 (1) 的上界，左侧不超过 $\|W\|_p$。$T=V_t\otimes Y$、$W=J_q(V_t)\otimes J_q(Y)$ 分别取等。对 $t=0$，上界只对左下块为零的子空间使用；对偶仍可对任意 $W$ 使用但右端删去该项。这不把完整低指数问题化为三角问题。

本证明不声称定性三角比较首次成立。参见 [Davis 团队的 Signed 方案](https://itsdavis.com/solved-conjectures/results/audenaert-norm-compression/signed/) 关于缺失槽及加权比较的先行讨论。本文从 (3) 直接推演 (5) 的定量亏量并证明全维的开扇区推论，不以外部稿的真实性为前提。与 [L06c](L06c-weighted-support.md) 的条件不同，本文可让 $a,d$ 任意小，但要求最大槽对面的 $t$ 相对于 $ad$ 足够小；既未证明 $\varepsilon_q$ 可取到 $1$，也不涉及任意列数的归约。

