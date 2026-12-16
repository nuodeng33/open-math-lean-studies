# R12a：长行小谱，互补压缩节点不低于几何中点

沿用 [R12](R12-long-row-compact.md) 的 $q,d,h,n,m,e,t,r,w$ 及互补压缩变分 $Z$。本稿证明：若
$$
  0<t\le 7/320,\qquad 0<w\le1/2,\qquad
  t\le J,\qquad J^n=M=w+(1-w)t^{2n},
$$
则 R12 (1) 对 $b=8uv/5$ 成立；其中 $uv=r+w(1-w)(1-r)^2$。此处 $J$ 是互补压缩节点，$\sqrt{1\cdot r}=t$。**不含 $J<t$**。经典证明，附 [check_r12a.cpp](check_r12a.cpp) 仿射区间证书，未 Lean。

## 1. 参数紧化和低段核

写 $j=\sqrt J,\ s=t/J,\ a=sj=t/j,\ p=s^h,\ P=p^2,\ S=s^2,\ B=a^{2n}=PSM,\ C=a^{2d}$。由 $M\le(1+(7/320)^{8/3})/2<(4/5)^3$，故 $0<j<4/5,\ 0<s\le1$。以下不用远离零的假设。记
$$
 W=b/M=\frac85\left[PC+(1-B)(1-M)\left(\frac{1-r}{1-MB}\right)^2\right],
 \quad \gamma=r/b=PC/W,\quad
 E=(1-B)(1-j^{2d}),\quad f=E+B .
$$
在 $0<z=\sqrt x$ 取 R12 (2) 的切线下界。记
$$
 U(y)=h-\frac{d y^{2d}}{1-y^{2d}}+\frac{n y^{2n}}{1-y^{2n}},\qquad
 U=U(j),\ D=1-U,\ A=\frac{2U}{1-J},\ Z_1=JA,\ L=1-A-Z_1.
$$
对高段记 $Q(z)=Z_1+Lz+A z^2$。R12 的 Stieltjes 公式给 $U>0,\ L\ge0$：令 $c=j+1/j$，则 $A+Z_1=-c\Phi_n'(c)/\Phi_n(c)\le c/(c+1)$。相应低段
$$
 U_0=U(a),\quad D_0=1+U_0,\quad C_0=2U_0/(1-a^2),\quad
 A_0=a^2 C_0,\quad L_0=1-C_0-A_0,\quad
 f_0=C,\ f_1=(1-M)(1-C),\ F=f_0+f_1,\ T=d f_0+D_0 f_1 .
$$
$Z(1)=f,\ Z'(1)=p_1=dB+DE,\ Z(r)/r=PF,\ Z'(r)=PT$。写
$$
 g=\frac{f-rPF}{1-r},\quad q_0=q_Z=\frac{2g-p_1-PT}{(1-r)^2},
 \quad K=\frac{g-p_1}{1-r},\quad F_2=K+(r+b)q_0,\quad K_0=K-\gamma(r+b)q_0 .
$$
在低段用 $y=t/z$，按低次在前排列
$$
 \begin{aligned}
 Q_0&=(1-e,e),& Q_1&=(A_0,L_0,C_0),\\
 N_0&=(-d(1-e),-he),&N_1&=(-D_0A_0,U_0(2D_0-1),U_0 C_0),\\
 N&= f_0 N_0Q_1+f_1N_1Q_0,\qquad &Q_l&=Q_0Q_1 .
 \end{aligned}
$$
由 R12 (2)，低段 $R_Z=P N(y)/Q_l(y)$；特别 $N(0)=-(1-e)a^2 C_0 T$，三次项为 $e C_0(T-F)$。高段 $R_Z$ 的纯幂项为
$$
 B\frac{-he-d(1-e)z}{e+(1-e)z}
 = -hB-\frac{e(1-e)zB}{e+(1-e)z}
 \ge -hB-(1-e)zB,\qquad \text{并且}\quad \ge -dB.                  \tag{2}
$$

## 2. $q_0\ge0$：取实际移位，不让 $t\to0$ 吞掉余量

目标变分直接取 $Z$。记
$$
 \Omega=T-F+MCK+Cq_0[b(r-2)-1]/W,\quad
 K_0-EU-hB=rP\Omega .
$$
第二式用 $r=MPC$ 和 $f-p_1=EU+hB$ 展开。证书核验 $K,\Omega\ge0$。

**低段。** 写 $Y=a^{2d/3}$，从有限组正有理数中选 $\lambda$，分割点 $z_0=t/(\lambda Y)$。在 $y\ge\lambda Y$ 只须
$$
 W y^2 N(y)-Y^3 q_0[1+b(2-r)](1+y)^2Q_l(y)\ge0 .                  \tag{3}
$$
确实在 R12 (3) 右边，删去 $rK$ 项与 $r q_0(r+b)x$ 项后，以 $b$ 代替乘在 $R_Z$ 上的 $x+b$ 即得；(3) 已保证 $R_Z\ge0$。证书将 (3) 的第 $i$ 次系数先除 $Y^{\max(3-i,0)}$，利用 $a^2/Y=a^{2-2d/3}$，使所有幂非负。Horner 平移时从 $i+1$ 到 $i$ 的乘数在 $i<3$ 取 $\lambda$，其余取 $\lambda Y$，即平移后各系数仍同次缩放。若 $W(T-F)\ge C q_0[1+b(2-r)]$ 可先舍掉五次项。最终各系数非负。

**高段。** 先用 (2) 的第一条下界，将 R12 (3) 右侧乘 $Q(z)$。记 $R=(-UZ_1,-U(1-2U),-DA)$，所得为
$$
 (z^2+b)E R+Q\{(1+z)^2(F_2 z^2+b K_0)-hB(z^2+b)\}
              -(1-e)Bz(z^2+b)Q.                                  \tag{4}
$$
为便于核验，先略去最后的显式减项，令 $I=K_0-EU-hB,\ V=F_2-EU$。其余系数可自下而上依次下估为
$$
 \begin{array}{ll}
 0:\ bZ_1 I,\qquad &1:\ 0,\\
 2:\ b Z_1[K_0-E(1+2U)+(1+\gamma)^2q_0],&
 3:\ 2 Z_1 V+b(1+2U)K_0+L(V-hB),\\
 4:\ 2D V-2 Z_1(F_2+ED)-hAB,&
 5:\ (1+2U)F_2,\qquad 6:\ AF_2 .
 \end{array}                                                       \tag{5}
$$
一阶删去 $bL I+2bZ_1(K_0-EU)$，二阶删去 $b(A+2L) I+2b LhB+Z_1 I$，四阶删去 $Ab K_0+ED Z_1$，均非负。程序补回 (4) 的最后减项，取 $Z_*=p j^n a^{d/3}=t/Y$，代 $z=Z_* X$ 后整体除以 $b Z_*^3$。其中两个易错的商为
$$
 \begin{aligned}
 [K_0-E(1+2U)+(1+\gamma)^2q_0]/P
 &= hSM+r\Omega+q_0 C(2+\gamma)/W+nSM-T\\
 &\quad+q_0 MC(2-r)+2MC(f-PF)/(1-r),\\
 V/b&=\gamma P\Omega+(1+\gamma)^2 q_0+h PS/W .
 \end{aligned}
$$
这是代码的 t1 和 t3；$J P/Z_*=j^{2d/3}s^{h-d/3}$，指数均正。核验在 $X\ge1/\lambda$，按 $X=X'+1/\lambda$ 平移。原第五、六次项非负；若平移后四次项可能负，可用原四次项 $(p a^{d/3})P_4$ 和原五次项 $(p a^{d/3})^2 P_5$，以 $4[\text{平移后三次系数}]P_5\ge P_4^2$ 整体吸收三至五次。否则直接以 R12 的系数/区间判据验余下各项。

## 3. $q_0\le0$：以正幂消去三阶差商

本段证书先核 $j\le1/4,\ T>F$。取 [L19a §1](L19a-uniform-low-row.md) 的本行压缩变分 $U_-(x)=x^n$，并置
$$
 g_-=\frac{1-r^n}{1-r},\quad q_-=\frac{2g_--n-nr^h}{(1-r)^2}>0,\qquad
 \lambda=-q_0/q_-,\quad K_d=K+\lambda\frac{g_- -n}{1-r}.
$$
实取 $Z+\lambda U_-$，其三阶差商为零。证书核 $K_d>0$。为在 $j\downarrow0$ 不直接除零，使用
$$
 \frac{\lambda}{j}\le
   \frac{d(1+M)+2j^3/(1-r)}{q_-(1-r)^2}.                             \tag{6}
$$
确实 $PT=P[n(1-M)(1-C)/(1-B)+d M C]\le nP-n S j^{2d}+dMSj^{2d}$，因 $B\le M$。又 $p_1=d-nM(1-B)(1-j^{2d})/(1-M)\le d$，$g\ge1-j^{2d}-r/(1-r)$。用 $1-P\ge h(1-S),\ j^{2d}\le j\le h$ 及 $r\le j^4$，即得 (6)。

分割点另取 $z=cj$，$c$ 从程序所列正有理数选出。低段仅须 $N(y)\ge0$ 在 $y\ge a/c$（正幂自身凸且 $K_d>0$）。平移 $a/c$ 后常数项单独除以 $a$；三次项由 $T>F$ 已知非负。

高段用 (2) 中的 $-dB$，正幂对 $R$ 的贡献下界为 $h$：由 $z^e\le1-e+ez$ 得 $z^{2n}\ge z^3/(1-e+ez)$，对应余量为
$[h(1-e)+(1-ne)z]/(1-e+ez)\ge h$。故只需
$$
 E R(z)+[K_d(1+z)^2-d B+\lambda h]Q(z)\ge0.
$$
令 $I_d=K_d-EU-hB+\lambda h=r[P(T-F)+\lambda h r^h+rK_d]\ge0$，其中等式来自组合差商为零。逐项展开，常数项为 $Z_1(I_d-eB)$；一次、二次项分别为
$$
 L(I_d-eB)+2Z_1(K_d-EU),\qquad
 A(I_d-eB)+2L(K_d-EU)+Z_1[K_d-E(1+2U)].
$$
以 $I_d\ge0$，$K_d-EU\ge-h\lambda$ 下估，三次系数为 $(1+2U)K_d$，正四次项舍去。代 $z=j X$，除以 $j^3$ 并用 $B/j^2= S P j^{2h}$ 即为程序 PH，验证 $X\ge c$。

## 4. 重放

使用 [check_r12.cpp](check_r12.cpp) 的 jet 及 R12 §4（含 [入口澄清](R12-erratum.md)）全部运算契约；不调用其 main。单独编译 [check_r12a.cpp](check_r12a.cpp)（同目录），按首行命令。用三个单位闭区间坐标给 $j=4x_1/5,\ s=x_2^4,\ d=1/2+x_3/6$。对 $0<x\le1,\ \alpha>0$，当 $x$ 的外包触及零或相对宽时，另以端点夹逼 $x^\alpha$：用正上界与指数下界作上端点，用正下界及指数上界作下端点（过小可直接取零）。这只用 R12 的标量幂运算。包络可能触及零不代表要代入 $j=0$ 或 $t=0$。只在 $t>7/320$ 或被检符号分支不可能时剪枝。两次独立重放分别 3974、352 叶，最大深度 16、13。正节点处的原函数连续，$x=0$ 由极限；两种分支在 $q_0=0$ 各自成立。
