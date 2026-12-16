# R18：连续谱指数 $4\le q\le6$ 的混合矩桥

本篇把 [R16](R16-sixth-mixed-moments.md) 的六次矩方法改成连续指数。用的是 $a=q/3$，不是 [R17](R17-fifth-mixed-moments.md) 中单点 $q=5$ 取 $a=2$ 的特殊比例。结论只给出带参数的矩比较与三射线排除范围；另需处理小权余支和两射线。经典证明，附 [有理系数证书](check_r18.py)，未 Lean。

## 1. 参数与命题

在 [R15](R15-complementary-power-transfer.md) 中取
$$
 K=q-1,\quad d=q/2,\quad a=q/3,\quad b=2q/3,\quad
 s=6/q\in[1,3/2],\quad t=r^{1/s},\quad h=t^{3-s}.
$$
即二阶标量参考 $H$ 的谱为 $1,r\ (0<r<1)$；$P$ 选短行，最大谱权 $w\in(0,1/2]$。另取任意有限维 $A\succeq0$，对应行投影也记 $P$。设
$$
 \begin{gathered}
 c=w/[(1-w)t^3],\quad O=1+ct^3,\qquad
 D_j=w+(1-w)r^j=(t^{sj}+ct^3)/O,\qquad M_j=PA^jP|_{\operatorname{ran}P},\\
 \Delta_j=\operatorname{tr}P A^j(I-P)A^{q-j}-
          \operatorname{tr}P H^j(I-P)H^{q-j},\\
 \operatorname{tr} M_q=D_q,\qquad \Delta_d\ge0,\qquad
 \epsilon_K=D_K^{q/K}-\operatorname{tr}M_K^{q/K}>0 .
 \end{gathered}                                                   \tag{1}
$$

令 $E_c,X_c,U_c,V_c$ 唯一使下式在 $z=t,1$ 都有二重零（含重数更高）：
$$
 \pi_c(z)=E_c-X_c z^s-t^3(c+t)z^2+U_c z^3-t^2(1+ct)z^4+V_c z^{6-s}.
 \qquad \tau=\frac{X_c}{t^3(c+h)} .                                \tag{2}
$$

**混合矩引理。** 若 $\tau>0$，则
$$
                       \Delta_a+\tau\Delta_1>0 .                    \tag{3}
$$

若 $\tau\le0$ 且 $c\le1$，直接有 $\Delta_a>0$。事实上按 R15 §2 的正行列式与 Cramer 法则，$U_c$ 严格正且随 $c$ 增，$X_c$ 与
$\Gamma-(c+t)/(1+ct)$ 同号，这里 $\Gamma$ 取 R15 中的 $q,a,r$。具体地，把指数 $s$ 的列换成 $t^3(c+t)$ 乘指数 $2$ 的列再加 $t^2(1+ct)$ 乘指数 $4$ 的列，后者与 $3$ 调序一次，而对应未知量为 $-X_c$；两行列式绝对值之比为 $t\Gamma$（$4$ 项比 $2$ 项）。故 $\tau\le0,c\le1$ 正是 R15 (1) 的区域。

**三射线应用。** 对 R15 §4 的严格全局最坏点，两侧均有短行配平和 $\epsilon_K>0$，以及 $\Delta_1>0$。当三条标量列外积线性无关时，[L19 §3](L19-two-channel-support.md) 给出
$\Delta_a+R\Delta_1\le0$，其中 $R=\alpha/\beta>0$ 为该稿在 $(1,r)$ 的双切系数比。因此在 (1) 条件下、$c\le1$ 时，只可能余下 $\tau>R$。上侧 $p=2q/(q-1)$ 由 [U63](U63-cancelled-mass-half-power.md) 与 [U05](U05-cross-gap.md)（$q=4$ 另见 [R10](R10-continuous-upper-wy.md)）已有 $\Delta_d>0$，$c\ge1$ 则用 [U64](U64-cubic-row-transfer.md)；下侧 $p=2q/(q+1)$ 只能在另证半幂输入处用本篇，不从上侧转移此假设。两射线仍可用 (3)，但不能直接用三射线曲率前提。

## 2. 标量预算与矩阵传递

下设 $\tau>0$。由 R15 的 $\Gamma<3(2-s)/[2(3-s)]\le3/4$，
$$
    t<3/4,\qquad 0<c<c_*=\frac{\Gamma-t}{1-\Gamma t}
                 <\frac{3-4t}{4-3t}.
$$
用 $x=z^s$，置
$$
 \begin{gathered}
 \Pi(x)=\pi_c(z)/O,\qquad \lambda=\frac{U_c}{2t^3(1+c)},\qquad
 \zeta=V_c/O+\tau D_1=\frac{3E_c}{(3-s)t^3(c+h)},\\
 \beta_0=\frac{2(t^{s-2}-1)}{3(1-t)},\quad
 \alpha_0=\frac{1-t^s+\beta_0(1-t^3)}{1-t^2},\qquad
 \Theta(x)=z^s-t^s-\alpha_0(z^2-t^2)+\beta_0(z^3-t^3),\qquad
 \Omega(x)=\frac{1+x^a/D_a}{2},\\
 J=D_a^{1/a}/D_1\ge1,\qquad C=\frac{K\tau^2D_K}{2\zeta}J^{q-2}.
 \end{gathered}
$$
$\zeta$ 的等式由两节点上 $d\Pi(x)-x\Pi'(x)$ 取参考平均得到。下文证明 $E_c,V_c>0$ 及
$$
 C\beta_0^2<\lambda,\qquad
 \Pi(x)\Omega(x)\ge C'\Theta(x)^2,\qquad
 C'=\frac{C}{1-C\beta_0^2/\lambda}\qquad(x\ge0).                   \tag{4}
$$

先由 (4) 推出 (3)。写 $\mathfrak D_j(Y,X)=\operatorname{tr}(Y^j-X^j-jX^{j-1}(Y-X))$。若 $Y^a\preceq J^a X^a$，$X,Y\succeq0$，则
$$
             \mathfrak D_q(Y,X)
      \le \frac{qK}2J^{q-2}\operatorname{tr}X^{q-2}(Y-X)^2 .        \tag{5}
$$
确实令 $R_0=Y-X,\ Z=X+lR_0,\ 0\le l\le1$。由 $1<a\le2$ 的算子凸性，$Z^a\preceq J^a X^a$。按谱基两点差商和 $x^{q-2}$ 的凸性，
$$
 \frac{d^2}{dl^2}\operatorname{tr}Z^q
 \le qK \operatorname{tr}Z^{q-2}R_0^2
 \le qK J^{q-4}\operatorname{tr}X^{q-4} Z R_0^2 Z .
$$
末步是 $0\le q-4\le a$ 的 Löwner–Heinz，零次幂取单位阵。差商在零同样连续，也可先对迹求导时正则化再取极限。在 $R_0$ 的单位谱向量上设谱值为 $u$、$X^j$ 的矩为 $x_j$。有 $-x_1\le lu\le(J-1)x_1$；凸二次式 $x_{q-2}+2lu x_{q-3}+(lu)^2x_{q-4}$ 在两端都不超过 $J^2 x_{q-2}$，用 $x_1 x_j\le x_{j+1}$ 即得。乘 $u^2$ 求和、积分即 (5)。

置 $X=(M_a/D_a)^{1/a}$，
$E=M_1-D_1X,\ F=M_d-D_dX^d,\ G=M_K-D_KX^K,\ \rho=q/K,\ H_0=\zeta D_K^{-1/K}$。取 $X$ 的正交单位谱基 $e_i$，谱值 $l_i$；$l_i=0$ 时 $Ae_i=0$，可删。令 $\nu_i$ 为 $A$ 在 $e_i$ 上的谱分布。混合函数
$$
 \begin{aligned}
 \mathcal E
  &=\lambda\operatorname{tr}M_d^2+(H_0/\rho)\operatorname{tr}M_K^\rho
       -\operatorname{tr}M_a M_b-\tau\operatorname{tr}M_1 M_K\\
  &=\sum_i l_i^q\int\Pi(x/l_i)\,d\nu_i
       +\lambda\operatorname{tr}F^2+(H_0/\rho)\mathfrak D_\rho(M_K,D_KX^K)
       -\tau\operatorname{tr}EG .
 \end{aligned}                                                     \tag{6}
$$
这里在 $D_j$ 处能量为零，因为沿参考谱同比伸缩的导数等于 $x\Pi'(x)$ 的参考平均；在 $D_j X^j$ 处逐项展开，$M_a=D_aX^a$ 固定，故一次项正是 (6) 的积分。取 $Y=X+\tau E/\zeta$，为 $X$ 与 $M_1/D_1$ 的凸组合，由算子 Jensen，$M_1^a\preceq M_a,\ Y^a\preceq J^a X^a$。对 $M_K,D_K^{1/K}Y$ 用迹 Young，并减去 $D_KX^K,D_K^{1/K}X$ 处的取等式及一次项，由 (5) 得
$$
 (H_0/\rho)\mathfrak D_\rho(M_K,D_KX^K)-\tau\operatorname{tr}EG
 \ge-(\zeta D_K/q)\mathfrak D_q(Y,X)
 \ge-C\operatorname{tr}X^{q-2} E^2 .
$$
固定 $i$，$\Omega(A/l_i)^{1/2} e_j$ 彼此正交，模方为 $1/h_{ij}$，$h_{ij}=2l_i^a/(l_i^a+l_j^a)$。按 (4) 及 Bessel，在这些方向投影 $\Omega(A/l_i)^{-1/2}\Theta(A/l_i)e_i$ 得
$$
 l_i^q\int\Pi(x/l_i)\,d\nu_i\ge
 C'\sum_j h_{ij}|l_i^{d-1} E_{ji}+\beta_0 F_{ji}|^2.
$$
因为 $l_i^d\Theta(A/l_i)e_i$ 的短行分量正是 $l_i^{d-1} E e_i+\beta_0 F e_i$。用 $h_{ij}+h_{ji}=2$ 将 $\operatorname{tr}F^2$ 改写为 $\sum h_{ij}|F_{ji}|^2$，配方后得到
$C\sum h_{ij}l_i^{q-2}|E_{ji}|^2\ge C\operatorname{tr}X^{q-2}E^2$，末步按 $i,j$ 配对用 $(l_i^a-l_j^a)(l_i^{q-2}-l_j^{q-2})\ge0$。因此
$$
  0\le\mathcal E=\Delta_a+\tau\Delta_1-\lambda\Delta_d-H_0\epsilon_K/\rho,
$$
证明 (3)。

## 3. 将 (4) 归约到 $c=0$

$E_c,X_c,U_c,V_c$ 都是 $c$ 的仿射函数，且 $E_c=(1-c)E_0$：若 $c=1$，则 $z^6\pi_1(t/z)/t^3$ 与 $\pi_1(z)$ 的 $2,3,4$ 次项相同；两式之差是由 $0,s,6-s,6$ 次构成的四幂组合，双零迫其恒零，故 $E_1=0$。

在 $c=c_*$ 时 (2) 是 R15 第一双切式的正倍数，故 $\pi_{c_*}\ge0,\ V_{c_*}>0$。§4 给 $E_0,V_0>0$，以及 $\pi_0$ 除两节点外严格正。于是 $0\le c<c_*$ 上，$E_c,V_c>0$ 且
$$
      X_c=(1-c/c_*)X_0,\qquad \pi_c\ge (1-c/c_*)\pi_0 .
$$
在两节点 $\Theta=\Pi=0$，其余处只需验证
$$
                 \frac{C\Theta^2}{\Pi\Omega}+\frac{C\beta_0^2}{\lambda}\le1.
$$
左侧两项分别不超过 $c=0$ 时相应项的 $L_1,L_2$ 倍，其中
$$
 \begin{gathered}
 L_1=\frac{1-c/c_*}{1-c}J^{q-2}\frac{1+ct}{O},\qquad
 L_2=\frac{(1-c/c_*)^2(1+c)}{1-c}J^{q-2},\\
 OC=\frac{K(3-s)X_c^2}{6E_c}J^{q-2},\qquad
 J^{q-2}=\frac{(1+ct)^{3-s}O^{(2-s)(3-s)/s}}{(1+ch)^{2(3-s)/s}} .
 \end{gathered}
$$
这里用 $\Omega_c\ge O\Omega_0/(1+ct)$ 及 $U_c\ge U_0$。

两倍数都不超过 1。对 $c$ 取对数导数，记 $D_*=(1+t)/(3-4t)\le1/c_*-1$。有
$$
 \begin{aligned}
 (\log L_2)'&\le-2D_*+2t+2t^3<0,\\
 (\log L_1)'&\le-D_*+t^3+
 \max(3t-10t^2/3,\ 5t/2-2t^2)<0 .
 \end{aligned}
$$
第一项用 $[ \log((1-c/c_*)/(1-c))]'\le-D_*$；$L_2$ 另有因子 $1-c^2$。第二式用 $t^2\le h\le t$，
$6/s-2\ge2+(8/3)(3/2-s)$，使正负两项共用分母 $1+ct$ 后对 $s$ 作仿射上界，再用上界为正。两个严格号由 §6 的 mono 证书。

## 4. 零权双切式的一致下界

以下仅本节用 $E,X,U,V$ 表示四个**标量**：
$$
 \begin{gathered}
 E_0=t^5 E,\quad X_0=t^{5-s}X,\quad U_0=t^2U,\quad V_0=t^2V,\\
 E=\frac{3-s}3(X+hV),\qquad U=2t+\frac{s X-(6-s)hV}{3},\\
 X=(1-t)\mathcal A/\mathcal D,\qquad V=(1-t)\mathcal B/\mathcal D,\\
 \mathcal A=3(2-s)-3(4-s)t+h[(6-s)(1+t)-4(3-s)t^3+2(3-s)t^4],\\
 \mathcal B=s(1+t)+4(3-s)t^3-2(3-s)t^4-3h[4-s-(2-s)t],\\
 \mathcal D=(3-s)(1-h)[s(1-ht^3)-(6-s)(h-t^3)] .
 \end{gathered}                                                     \tag{7}
$$
由 (2) 在 $t,1$ 的值与对数导数消元即得。已有 $X>0$，以下小型有理不等式由 §6 的 small 证书给出：
$$
 \begin{aligned}
 \mathcal B&>0,\qquad \mathcal D\ge(1-t)(3-s)\mathcal B,\\
 3(3-s)\mathcal B&\ge2(1+4t)\mathcal A,\qquad
 3(2-s)\mathcal B\ge s(1+t)^2(\mathcal A+h\mathcal B).
 \end{aligned}                                                     \tag{8}
$$
故 $E,V>0,\ V\le1/(3-s),\ X\le3/[2(1+4t)]$，并由最后一式与 ratio 证书，
$$
          \frac VE\binom{6-s}5
       \ \ge\ \frac{s(1+t)^2}{(3-s)(2-s)}\binom{6-s}5
       \ \ge\ \frac{23}{50}(1+t)^2 .
$$

令 $y=z/t,\ D(z)=(z-t)(z-1)$。对 $z\ge0$，
$$
 \frac{\pi_0(z)}{D(z)^2}\ge
 t^3 E\left(1+\frac{23}{50}(1+t)^2\frac{y}{1+ty/12}\right).         \tag{9}
$$
左边按连续延拓正是四阶差商 $[t,t,1,1,z]\pi_0$，在 $z=0$ 是 $t^3 E$。求导时仅 $-X_0 z^s,V_0 z^{6-s}$ 两项有贡献。前者非负贡献（五阶导非正，$s=1$ 为零）；后者除 $V_0$ 后的导数为五阶差商
$[t,t,1,1,z,z]x^{6-s}$，由 Hermite–Genocchi 和凸函数 $x^{1-s}$ 的 Jensen，在 $z>0$ 不小于
$\binom{6-s}5[(1+t+z)/3]^{1-s}$。从零积分，再用 Jensen，所得差值至少
$$
 V_0\binom{6-s}5 z \left(\frac{1+t+z/2}{3}\right)^{1-s}
 \ \ge\ V_0\binom{6-s}5 \frac{z}{1+z/12}.
$$
末步因 $(1+t+z/2)/3\le(1+z/12)^2$。积分可先从正数开始再取连续极限。这证明 (9)，未对 $z$ 设置截断。

## 5. $\Theta$ 的两侧控制与最终吸收

置
$$
 B_0=\frac{t^{s-1}(1-t^{2-s})}{1-t^2},\qquad
 D_s(z)=\frac{[0,t,1]x^s-[z,t,1]x^s}{z(t^{s-2}-1)/(1-t)}
 \quad (z>0).
$$
则
$$
 \frac{\Theta(x)}{D(z)B_0}=-\frac13+(1+t)y\left(\frac23-D_s(z)\right).
                                                                        \tag{10}
$$
由对 $\Theta$ 取二阶差商即得。$s=1$ 时 $D_s=0$。当 $1<s\le3/2$，对 $x^s$ 用核 $x^2/(u+x)$、权为正常数乘 $u^{s-2}\,du$ 的积分表示。因 $-[0,0,t,1]x^s=(t^{s-2}-1)/(1-t)$，$D_s$ 是 $u/(u+z)$ 在密度正比于 $u^{s-2}/[(u+t)(1+u)]$ 下的均值。两端均可积，随 $s$ 增似然比递增，故
$$
     0\le D_s(z)\le D_{3/2}(z)=\frac1{(1+\sqrt y)(1+\sqrt{ty})}.
$$
末等式也可用 $x^{3/2}$ 直接算差商。于是由 low 证书对 $b_0=\sqrt y$ 用 $b_0^2(1-2b_0)/[3(1+b_0)]\le1/100$，得
$$
       -\frac13-\frac{1+t}{100}
 \le \frac{\Theta(x)}{D(z)B_0}
 \le \frac{2(1+t)y-1}{3}.                                          \tag{11}
$$

仍用 (7) 的标量，置 $u=hV/X$。由 (8)，
$$
 u\ge a_*=\frac{t^2(1+4t)}3,\qquad
 \frac UX\ge d_*=\frac13+
             \left(2-\frac{10\sqrt t}{9}\right)\frac{2t(1+4t)}3 .
$$
第二式用 $h\le t^{3/2},\ V\le2/3$。在 $c=0$，$J=1,\ \lambda_0=U/(2t)$。代入 $C_0$ 并用 $(1-t^{2-s})/(1-t)\le1$ 得
$$
 \frac{C_0 B_0^2}{t^3 E}\le
 \frac{3K}{2(3-s)(1+t)^2(1+u)^2},\qquad
 \mu=\frac{C_0\beta_0^2}{\lambda_0}
       \le\frac{4Kt^2 X}{9(1+u)U}.
$$
由 bound 证书，
$(1+a_*)(1+a_*-20t^2/(9d_*))\ge25/28$，故
$(1+u)^2(1-\mu)\ge25/28$。特别 $\mu<1$，且 $3K/[2(3-s)]\le15/4$ 给
$$
                    \frac{C'_0 B_0^2}{t^3 E}
               \le\frac{21}{5(1+t)^2}.
$$
结合 (9)、(11) 和 $\Omega_0=(1+y^2)/2$，负侧用
$(21/5)(1/3+1/100)^2<1/2$ 即够。正侧等价所需充分式为
$$
 (1+y^2)\left(1+\frac{ty}{12}+\frac{23}{50}(1+t)^2y\right)(1+t)^2
 \ge\frac{14}{15}(2(1+t)y-1)^2(1+ty/12),
$$
见 high 证书。故 (4) 对 $c=0$ 成立，结合 §3 即得全域。

## 6. 整数复核规格

运行 `python3 -IB check_r18.py`（SymPy，开启断言）。先将 $t^s=t^3/h$ 代入四列，检查 (7) 及两项通用恒等式。每个有理多项式清正整分母，对区间左右端 $u_i/k_i$ 作代换 $(u_0+u_1 Z)/(k_0+k_1 Z)$，乘分母的实际次数方，逐系数验非负。无穷端取 $(1,0)$，有限端连续延拓。各图的次序与域为：

* small：$t=u^2,\ s=1+z/2,\ (u,z,b_0)\in[0,7/8]\times[0,1]^2$。设 $v=1-z+zu$。由 $u^z,u^{-z}$ 关于 $z$ 的凸性，
$t^2\le vh\le u^3[(1-z)u+z]v$；让 $vh$ 在此区间按 $b_0$ 仿射取值。分别乘 $v,v^2,v,v^2$ 验 (8)。真实 $u>0$ 时 $v>0$；首式严格正，因为 $u$ 在开区间，$z,b_0$ 的四个端角各至少有一个正的 $u$ 系数（次数为 $(9,3,1)$ 的 $80$ 个系数位中仅 $2$ 个零）。
* bound、mono：$t=u^2$，在 $u=1/2$ 劈开 $[0,7/8]$。bound 清去正的 $d_*$；mono 清 $3-4t$，实用时 $t<3/4$。
* ratio 用 $z=2(s-1)\in[0,1]$。low 用 $b_0\in[0,3/10],[3/10,7/20],[7/20,\infty)$。
* high：$0\le t\le3/4$，$y$ 按 $0,2,3,\infty$ 分段。

19 张图中，按组计严格正系数为 small：78、278、150、306；bound：各 18；ratio：7；mono：六张各 9；low：三张各 4；high：三张各 20。所有负系数计数均为零。
