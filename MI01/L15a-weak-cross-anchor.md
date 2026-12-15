# L15a：弱交叉退化谱的双边际接触锚

用 [R04](R04-lower-interior.md) 及 [L15](L15-degenerate-hermite.md) 的记号，
$3<t\le7/2,\ K=t-1,\ a=t/K,\ \theta=a/2,\ q=2a$。
固定两个有限输出空间，考虑允许任意列和列宽的未正则化严格下界最坏点，
仍取短行在第二行。记
$$
 W=\begin{pmatrix}P&C\\ C^*&Q\end{pmatrix},\quad
 H=\begin{pmatrix}h&k\\k&l\end{pmatrix},\quad
 X=W^K,\ R=H^K,\ U=W^{t/2},\ T=H^{t/2}.
$$
本稿 $C$ 是交叉块、$P$ 是长行压缩，**不是** R04 的原表与行投影。
记 $b=\lambda_-(H)/\lambda_+(H)$，$w$ 为短轴在大谱线上的平方投影，
$d^2=w(1-w)$。假设
$$
              0<b\le1/64,\qquad 0<d^2\le b^t.                  \tag{1}
$$
**结论。** 可作行内酉变换与补零，得到 $Z\succeq0,\ \operatorname{tr}Z^2=1$，使
$$
  b\|(U-T\otimes Z)_{12}\|_2^2+
              (d^2/b^K)\|U-T\otimes Z\|_2^2\lesssim\Delta .      \tag{2}
$$
常数绝对，允许总 Gram 奇异、带符号梯度、零原块和变动维数。
于是由 L15，若另有三条独立原标量列外积，则 $p\downarrow3/2$ 的严格
最坏点不可能满足 (1)。不处理较大交叉，不直接排除任意给定表的严格反例。
经典证明，未 Lean。

## 1. 两端预算与正正锚列

由 $\operatorname{tr}H^t=1$、$w\le2d^2$ 及标量谱分解，
$$
  h\asymp R_{11}\asymp1,\quad l\asymp b,\quad R_{22}\asymp b^K,
  \qquad k\asymp R_{12}\asymp d,\qquad
  z:=R_{12}/\sqrt{R_{11}R_{22}}\le1/2 .
$$
最后一式例如由 $z^2\le d^2/[(1-w)^2 b^K]\le4b$。
依 [L05](L05-three-ray-lower-bound.md) (3)–(7) 及 R04，
$1/2\le\gamma<1$，$\operatorname{tr}W^t=1$，各行质量与 $H^t$ 对应相同。
写 $P_i=P,Q$，$h_i=h,l$。纯行测试、$YY^*=\gamma X$ 以及
$Y_{ij}=\gamma V_{ij}U_{ij},\ VV^T=R,\ \|U_{ij}\|_q\le1$
（此段 $Y,V$ 按 R04 §1）给
$$
 \|P_i\|_t\le h_i/\gamma,\qquad \|X_{ii}\|_a\le\gamma R_{ii},
 \qquad \operatorname{tr}P_iX_{ii}=h_iR_{ii}-\Delta.             \tag{3}
$$
末式从行质量扣去同一个实交叉量 $\mathcal C(W)=\mathcal C(H)+\Delta$。
令 $M_i=X_{ii}/\|X_{ii}\|_a$；分母非零，因行质量正而 $W^K,W^t$
的核相同。特别
$$
 1-\operatorname{tr}(\gamma P_i/h_i)M_i\le\Delta/(h_iR_{ii}).     \tag{4}
$$
$M_i$ 是真实边际重新归一，随后要替换的是测试形状，不是最坏点本身。

正正列指 $V_{1j},V_{2j}>0$，写 $r_j=V_{2j}/V_{1j}$。
正正列的交叉质量和至少为 $R_{12}$。按 R04，非负数 $\eta_j$
使 $\sum_{++} V_{1j}V_{2j}\eta_j\le\Delta/\gamma$。
在
$$
       R_{12}/(4R_{11})\le r_j\le 4R_{22}/R_{12}                  \tag{5}
$$
之外，两尾交叉质量分别至多 $R_{12}/4$：用
$V_{1j}V_{2j}=r_j V_{1j}^2=V_{2j}^2/r_j$。
故可选一列在 (5) 内且 $\eta_j\le2\Delta/(\gamma R_{12})$。
不需要 $r_j\asymp k$ 或该列质量有统一下限。记 $r=r_j,\ e=\eta_j$，
$A=U_{1j},\ B=U_{2j}$，$N_1=AA^*,\ N_2=BB^*$。两原块严格非零，
$\|A\|_q=\|B\|_q=1$。令 $A_1=A,A_2=B$，则同一列上
$$
 \operatorname{tr}P N_1=h/\gamma-r e,\quad
 \operatorname{tr}Q N_2=l/\gamma-e/r,\quad
 \operatorname{Re\,tr} A^* C B=k/\gamma+e .
$$
而且
$$
       PA+rCB=(h+rk)J_q(A)/\gamma,\qquad
       QB+r^{-1} C^* A=(l+k/r)J_q(B)/\gamma.                    \tag{6}
$$
确实 L05 (3) 对全部测试成立，在 $(A;rB)$ 处取等，
于非零槽作实微分即得。这里 $J_q(A)=(AA^*)^{a-1}A$。
不要求 $W$ 可逆，亦未沿原零槽作范数微分。

## 2. 换为两条真实边际，付一次相对误差

令
$$
 \epsilon_1=r\Delta/k,\qquad \epsilon_2=\Delta/(rkb).
$$
由 (5) 与 $ke\lesssim\Delta$，
$1-\operatorname{tr}(\gamma P_i/h_i)N_i\lesssim\epsilon_i$，
且 (4) 右端也 $\lesssim\epsilon_i$。
补零为方块，取 $A_i=N_i^{1/2}O_i$，$O_i$ 是各自的酉延拓；
记 $\widehat A_i=M_i^{1/2}O_i,\ G_i=\widehat A_i-A_i$。有
$$
 \begin{aligned}
 \|N_i^\theta-M_i^\theta\|_2^2
 +|\operatorname{Re\,tr}J_q(A_i)^*G_i|
 +h_i^{-1}\operatorname{tr}P_iG_iG_i^* &\lesssim \epsilon_i .
 \end{aligned}                                                \tag{7}
$$
给出细节以免把 $O(\sqrt{\epsilon_i})$ 当成一阶精度。
对 $S_i=\gamma P_i/h_i$，有 $\operatorname{tr}S_i^t\le1$。
对 $L=M_i,N_i$，迹 Young 亏量
$\operatorname{tr}S_i^t/t+\operatorname{tr}L^a/a-\operatorname{tr}S_iL$
控制 $\|S_i^{t/2}-L^\theta\|_2^2$；按两谱基是标量正比值比较，
齐次化后端点与中间双零均一致。由平方三角得第一项。
因两形状的 $F=\|\cdot\|_q^q$ 都为一，
第二项乘 $q$ 恰为 $b_{A_i}(\widehat A_i)$（$F$ 一阶余差），
在正形状两谱基中同样与第一项等价。
此外 $\operatorname{tr}N_i^{a-1}G_iG_i^*\lesssim\epsilon_i$
可由同一两谱基标量比较，$\|G_i\|_q^q\lesssim\epsilon_i$
可用 Clarkson 的中点估计，再有
$\|S_i-N_i^{a-1}\|_t^t\lesssim\epsilon_i$
（$t$ 次幂在 $N_i^{a-1}$ 的切平面亏量即上述 Young 亏量乘 $t$，
再用同一中点估计）。这些估计在 $q,t$ 所在大于 $2$ 的紧区间上一致，
见 [L08](L08-triangular-stability.md) §2。故
$\operatorname{tr}S_i G_iG_i^*\le\operatorname{tr}N_i^{a-1}G_iG_i^*
 +\|S_i-N_i^{a-1}\|_t\|G_i\|_q^2\lesssim\epsilon_i$，得 (7)。

用 (6) 和
$2\operatorname{Re\,tr}G_i^*P_iA_i=\operatorname{tr}P_i(M_i-N_i-G_iG_i^*)$。
最后一项及前两项之差皆 $O(h_i\epsilon_i)$。由此
$$
 \begin{aligned}
 k|\operatorname{Re\,tr}G_1^*CB|
       &\lesssim k(h/r+k)\epsilon_1\lesssim\Delta,\\
 k|\operatorname{Re\,tr} A^* C G_2|
       &\lesssim k(rl+k)\epsilon_2\lesssim \Delta/b,\\
 k|\operatorname{tr}G_1^*C G_2|
       &\le k(\operatorname{tr}PG_1G_1^*\operatorname{tr}QG_2G_2^*)^{1/2}
       \lesssim\Delta .
 \end{aligned}                                               \tag{8}
$$
前二式分别用 $kr\lesssim R_{22}$、$r\gtrsim k$，第三式只用 $W\succeq0$。
取 $\widehat A_1\widehat A_2^*=M_1^{1/2}O_1O_2^*M_2^{1/2}$，
以第二行内酉换基吸收 $O_1O_2^*$，所有行内形状同步换基。
令
$$
 D=M_1\oplus M_2,\qquad X_0=D^{1/2}(R\otimes I)D^{1/2}.
$$
由 (4)、(8)、
$\operatorname{tr}HR=1$ 以及 $R_{12}\asymp k$，
$$
 \operatorname{tr}W X_0\ge \gamma^{-1}-O(\Delta/b)\ge1-O(\Delta/b).
$$
依 [R03](R03-contact-modular-bridge.md) (3) 的定量 ALT，
$\operatorname{tr}X_0^a\le 1-c_0\|[D^\theta,T\otimes I]\|_2^2$，
$c_0>0$ 绝对；用 Hölder、迹 Young 及 $T_{12}\asymp d$，得
$$
 \|U-X_0^\theta\|_2^2+d^2\|M_1^\theta-M_2^\theta\|_2^2
                       \lesssim\Delta/b.                      \tag{9}
$$
这里 ALT 本身只用 $1<a<2$，两个标量谱的下界从未进入其常数。
若在此直接把 $M_2$ 全部换成 $M_1$，会损失所需的弱交叉精度。

## 3. 弱交叉的分块幂差

下证
$$
 \left\|X_0^\theta-T\otimes M_1^\theta
        -\operatorname{diag}\big(0,R_{22}^\theta(M_2^\theta-M_1^\theta)\big)
 \right\|_2
            \lesssim d\|M_2^\theta-M_1^\theta\|_2.                \tag{10}
$$
先除去 $R_{11}$ 的尺度，写 $M=M_1,\ N=M_2,\ s=R_{22}/R_{11}\le1$，
$J_1=M,J_2=sN$。于是 $X_0/R_{11}$ 的对角为两 $J_i$，
交叉为 $z J_1^{1/2}J_2^{1/2}$，$z\le1/2$ 如 §1。记
$$
 F_A=A(A+\lambda I)^{-1},\qquad
 G_A=\sqrt\lambda A^{1/2}(A+\lambda I)^{-1}.
$$
用 $x^\theta=(\sin\pi\theta/\pi)\int_0^\infty F_x\lambda^\theta
\,d\lambda/\lambda$，将 resolvent 围绕对角按 $z$ 展开。
减去两个对角的自身幂后，每条长度 $m\ge1$ 的交替路径
$i_0,\dots,i_m$ 给项
$$
 (-1)^{m-1}z^m\frac{\sin\pi\theta}{\pi}
    \int_0^\infty\lambda^\theta
 G_{J_{i_0}}F_{J_{i_1}}\cdots F_{J_{i_{m-1}}}G_{J_{i_m}}\,
 \frac{d\lambda}{\lambda}.
$$
确实左右夹对角 resolvent 平方根后扰动范数至多 $z$，
内部节点各合成一个 $F$，两端的 $\lambda^{1/2}$ 来自 $I-\lambda R_\lambda$。
逐个有限输入可交换积分求和：零端用几何级数与 $\theta>0$，
无穷端两个 $G$ 合计 $O_{M,N}(1/\lambda)$ 且 $\theta<1$。

从各项减去 $N=M$ 的对应式。只需逐个替换 $J_2$ 的因子。
写 $\mathcal E=\|M^\theta-N^\theta\|_2$。以下积分采用 $d\lambda/\lambda$。
对内点差有
$$
 \left(\int\lambda^{2\theta}\|F_{sN}-F_{sM}\|_2^2\right)^{1/2}
              \lesssim s^\theta\mathcal E .
$$
两谱基下先缩放 $s$，再把两个谱值较大者归一。较小者不超过 $1/2$ 时
用 $\min(1,1/\lambda)$，否则用标量导数乘谱差，核在 $\lambda<1$ 与
$\lambda>1$ 两端仍受同一上界。其余因子均收缩，保留一端 $G_L$，
利用 $\int G_L^2\,d\lambda/\lambda\preceq I$。
具体地以单位 HS 测试阵作迹对偶，先将该测试阵与毗邻的 $G_L$ 配成
HS 因子，再对 $\lambda$ 作 Cauchy，得此项范数 $\lesssim s^\theta\mathcal E$。

端点差不可直接使用相同积分，因为 $\theta>1/2$。
当 $m\ge2$，毗邻内点必为 $F_M$，有
$$
 \left(\int\lambda^{2\theta}\|F_M(G_{sN}-G_{sM})\|_2^2\right)^{1/2}
              \lesssim\sqrt{s}\,\mathcal E                     \tag{11}
$$
及伴随方向。事实上以 $x,y$ 为 $M,N$ 谱值，
$|G_{sy}-G_{sx}|\le\sqrt{s/\lambda}|\sqrt y-\sqrt x|$，
由 $z/(1+z^2)$ 的导数模至多一。乘 $F_x$ 后取上述平方积分，
平方根至多常数乘
$\sqrt s\,x^{\theta-1/2}|\sqrt y-\sqrt x|
 \lesssim\sqrt s\,|y^\theta-x^\theta|$。
其中 $x=0$ 时左边为零；积分换元后的两端可积因 $1/2<\theta<1$。
用另一端 $G$ 与迹对偶如上。若 $m=1$，两谱基下直接取
$\int\lambda^\theta G_x|G_{sy}-G_{sx}|$，
由同一个点态差界，结果也至多
$C\sqrt s\,x^{\theta-1/2}|\sqrt y-\sqrt x|$；
此时无穷端要求 $\theta<1$。以上全部常数对 $\theta\in[7/10,3/4]$ 一致。

因此每个差路径去掉 $z^m$ 后至多 $C(m+1)\sqrt s\,\mathcal E$。
对 $m$ 求和得到 $O(z\sqrt s\,\mathcal E)=O(d\mathcal E)$。
对角自身幂差已在 (10) 单独扣除；$N=M$ 时原幂即
$T\otimes M^\theta$。恢复固定有界的 $R_{11}$ 尺度得 (10)。

## 4. 合并

在 (2) 取 $Z=M_1^\theta$，由 (9)–(10) 上行和交叉块的误差平方均为
$O(\Delta/b)$，全阵误差平方至多
$$
       C\left(\Delta/b+b^t\|M_2^\theta-M_1^\theta\|_2^2\right)
               \lesssim b^K\Delta/d^2 ,
$$
因为 $R_{22}^{2\theta}\asymp b^{Ka}=b^t$ 且 $d^2\le b^t$。
这证明 (2)，可接 L15 的两个条件。
