# J44AH　同一完整目标上的 B/C 混合实提升：紧域与奇度

**作用与边界。** 沿 [J44V](../J44V/README.md) 的共同商、[J44AF](../J44AF/README.md) 的真实八次和 [J44S](../J44S/README.md) 的混合思路。这次固定**全部**目标，不是拿两个不同提升的局部度配对。允许有序 B 与 C 的两个非恒定读出同时出现。在下述开旗域的每个旗上：

* 从两张实叶之并乘一条实直线到 \((Y_7,Y_5,Y_3)\) 的共同读出 proper，对其余目标与旗的紧参数族一致，**总模二度为 1**。故每个完整实靶都有同靶混合实提升，含非正则值；每个靶都能选到这样的旗。
* 每个混合点上有两个三向量 \(\xi,\zeta\)。\(\xi=0\) 正好回到 C，\(\zeta=0\) 正好回到有序 B（都指该点的表示）。§6 给一个可以同时迫出任一图的边界检验，不需要分离每一张实支。

不曾证明对所有靶都能完成该检验，未判定 ABC 联合稠密或共同开缺口。混合点本身**不算**六乘法电路。没有用一次模素数消去的次数替代实紧性。

## 1　同靶的三行与两个缺陷

沿 J44AF §§1–2、5。\(Y\) 首一 32 次，31 槽零，输出才模 \(E=\langle1,X,X^2,X^4\rangle\)。res 为无穷远的负一次系数，不带负号。旗为 \((A,B,q)\)，q 带号。为便于核查，记
\[
\begin{gathered}
 k=(Y_{30}-3A)/2,\quad l=(Y_{29}-3B)/2,\quad
 \chi=(5AB-A Y_{29}-B Y_{30})/2+Y_{27}/3-Y_{30}Y_{29}/6,\\
 L=X^4+kX^2+lX,\quad Z=X^4+(A-k)X^2+(B-l)X,\quad
 u=2k-A,\quad v=2l-B,\quad h=\chi-Al-Bk+2kl.
\end{gathered}
\]
\(H=X^8+AX^6+BX^5+\chi X^3\bmod E\)，零常数，按 J44AF 唯一定 H 和 a 使
\(\Delta=Y-H^3(L+a)^2\) 次数至多 24、23 槽零。置 \(K_0=-\operatorname{res}(\Delta/(H^2L))/h,\ \delta=4(K_0-q^2)/3\)。
取 J44AF (1) 加后文两个开守卫：
\[
 h(l-B)\ne0,\quad 1/2<uv/h<2,\quad K_0>q^2>0,\qquad
 \text{(4)、(10) 成立}.                                               \tag{1}
\]
在 \(W=dZ+rX^2+sX\) 上置
\[
 2rs=h(d^2+\delta),\qquad \sigma=us+vr-hd,\quad D=H+W+c.
\]
于是 \(r,s,\sigma\ne0\)（见 [J44AG §1](../J44AG/README.md)）。置
\[
 T=\sqrt{Y/D+q^2D^2},\quad M_0=[T]_+,\quad
 S=-(\operatorname{res}TX)X^2-(\operatorname{res}TX^2)X .
\]
取首一形式根，多项式部含常数。由 \(G=\operatorname{res}TL=0\) 唯一定 c，斜率 \(3\sigma/4\)。另取任意实 m，
\(M=M_0+m,\ n=(mL+S)/q,\ N=qD+n,\ P=M+N\)。

在 \(E_+=\langle Z,X^2,X\rangle\) 上用
\[
 B_L(a,b)=\operatorname{res}(Lab/D),\qquad
 C_3(a,b,e)=\operatorname{res}(abe/D).
\]
二者不受 D 的 E 槽影响（换分母后最高零次且缺负一次）。\(B_L\) 在此基为 \((-h)\) 与二阶交换阵的直和。对次数至多八、缺七次的 F 置
\[
 \mathcal P(F)=a X^2+bX+(la+kb-g)Z/h,\quad
 (a,b,g)=(F_6-AF_8,F_5-BF_8,F_3-\chi F_8).
\]
这给 \(L\mathcal P(F)\equiv F\bmod E+\mathbb RD\)。记 \(a*b=\mathcal P(ab)\)，则 \(B_L(a*b,e)=C_3(a,b,e)\)。L 为单位；不假定结合律。

由 J44AF (3) **未取最后三行前**，\(F=[Y/D]_+-M^2+N^2\) 已至多八次且缺七次。取
\[
 \begin{split}
 \xi&=\mathcal P(F),\quad O=Y-P\xi,\quad R_j=(O\bmod D)_j,\qquad
 b_0=-2R_6/(3r),\quad\kappa=F_8-\xi_4,\\
 V&=[(O-b_0 M)/D]_+-M^2+N^2-\kappa D,\qquad
 \zeta=(V-\kappa n/q)_{>0}.
 \end{split}
\]
有 \(V\in E\)：\([P\xi/D]_+\) 与 \(L\xi\) 只差 E（用 \([M/D]_+=L+\mathrm{const}\) 和 \(\deg(M\bmod D)\le6\)）。按 J44AF §5，
\((M\bmod D)_{6,5,3}=-3(r,s,lr+ks-hd)/2\)，故仅须
\[
 \mathcal L=\left(R_7,\ R_5-sR_6/r,\ R_3-(lr+ks-hd)R_6/r\right)=0.        \tag{2}
\]
将 \(p=(Y_7,Y_5,Y_3)\) 平移只给这三行加同一向量，所有相应形状、\(\xi,\zeta\) 不动。故共同读出即在 \(p=0\) 取 \(-\mathcal L\)。同一提升的 (2) 等价于下式，且可改写：
\[
 \begin{split}
 Y&=D(M^2-N^2+\kappa D+V)+b_0 M+P\xi\pmod E\\
   &=D P' Q'+P'(\xi+b_0)+D(\zeta+V_0+\kappa^2/(4q^2)-b_0q)\pmod E,\\
 P'&=M+N-\kappa/(2q),\quad Q'=M-N+\kappa/(2q).
 \end{split}                                                          \tag{3}
\]
两行差为 E 项。第一行 \(\xi=0\) 即 C；第二行 \(\zeta=0\) 即有序 B。反向从任一原图在该旗上的表示，B 若半差常数为 \(n_0\)（扣掉 qD 后），取 \(\kappa=-2qn_0\)，把式 (3) 反代。C 取 \(\xi=0\)。商中的 \([P\xi/D]_+\) 至多八次、缺七次，故 J44AF §1 的取非负次与 11、10、9、7 槽仍给出相同的 \(M_0,m,S,Q,G\)，其中 \(m=q n_4\)。随后 \(\mathcal P\) 及 6 槽逐项唯一恢复上述读出。\(h\ne0\) 时第三、四门同 J44AF §5；B 后两门为 \(D Q'+(\xi+b_0)\) 的乘积部分再乘 \(P'\)，末读出加常数倍 D，无新除法。全程未把 B 做无序商。

## 2　实紧化：两叶各一次

取射影变量 \([t:d:r:s]\) 满足 \(2rs=h(d^2+\delta t^2)\)。若 \(\sigma=0\)，由
\((us+vr)^2\ge 2uvh(d^2+\delta t^2)\)
及 \(uv/h>1/2\) 得 \(d=t=0\)，再得 \(r=s=0\)，不可能。故**所有实点**用 \(\sigma=1\) 唯一表示，构成光滑椭球面：\(B_L\) 在 L 的正交补上定号为 \(-\operatorname{sgn}h\)，\(B_L(L,L)=2uv-h\)，补平方即可。\(t\ne0\) 时把 \(d,r,s\) 除 t、把本图 m 除 \(t^3\) 回到仿射值。两叶按原 \(\sigma\) 正负恰各一次；负 t 同样是一一换元。只计模二度，不从这里指定有向符号。

给 \(t,d,r,s,c,m\) 权 \(1,1,1,1,2,3\)，下文右上 h 指齐次化（非标量 h）。将 G 齐到 3，解 c；斜率仍 \(3\sigma/4\)。记
\[
 \begin{gathered}
 I=\operatorname{res}(Y/D),\quad I_e=\operatorname{res}(Ye/D),\quad
 H_1(a,e)=\operatorname{res}(M_0 ae/D),\\
 \mathcal B=\mathcal P(F-(mL+S)^2/q^2),\quad
 U=mL+S^h,\qquad X_*=U*U/q^2+t^2\mathcal B^h .
 \end{gathered}
\]
\(S,I,I_e,H_1,\mathcal B\) 分别齐到 \(3,5,6,2,4\)。这里 \(a,e\in E_+\) 先固定；\(I,I_e,H_1\) 的权界来自物理次数差 \(25,\ 25+\deg e,\ 5+\deg a+\deg e\)，每单位辅助权至少耗四物理阶，剩一阶不出现；还用 \(\operatorname{res}(ae/D)=0\)。\(\mathcal B\) 的界见 J44AF (6)，m 项正好 \(3mW\)。于是 \(X_*\) 为 \(\xi\) 的六权齐式。所用三行是
\[
 \mathcal R=t^2 I^h+\tfrac32 B_L(W,X_*),\qquad
 \mathcal J_e=C_3(U,X_*,e)+qt H_1^h(X_*,e)-q t^3 I_e^h,\quad e\perp_{B_L} W.
\]
这是 \(R_7\) 和 \(-q\operatorname{res}(Oe/D)\) 齐到 7、9，因为
\(\operatorname{res}(M e/D)=-3B_L(W,e)/2\) 且 E 自身全等方。仿射时取 \(e=X^2-sX/r,\ Z+hdX/r\)，这两项留数依次为
\(\mathcal L_2-A\mathcal L_1,\ \mathcal L_3-k\mathcal L_2+(Ak-D_4)\mathcal L_1\)，故与 (2) 有完全相同的局部模二度。紧化时可直接将 \(Z,X^2,X\) 中任意一组 \(\bmod L\) 的基沿 L 投到 \(W^\perp\)，因 \(\sigma=1\) 处处给标架。

在椭球上 \(\mathcal R\) 关于 m 的二次系数为 \(3/(2q^2)>0\)。在 (1) 内任何紧参数族上，球面总集紧，全部低次系数有统一界，二次系数有正下界。因此可在 \(|m|=M_*\) 两盖及以外统一取 \(\mathcal R>0\)。全柱的模二度为零（将首行同伦到正常数）。现在只须从中扣掉 \(t=0\) 的局部贡献，不是直接丢掉赤道。

## 3　赤道的一般方向

在 \(\sigma\ne0\) 处改用任一局部射影图，只改标架、乘单位。\(t=0\) 时须
\[
 B_L(W,U*U)=0,\quad U*(U*U)\parallel W.
\]
先取 \(d=1\)，写 \(b=h/(uv),\ x=r/u,\ y=s/v,\ T_0=x+y,\ a_0=3-b/(T_0-b)\)，则 \(2xy=b,\ \sigma=uv(T_0-b)\)。J44AF (5) 给 \(c=5b/(12(T_0-b))\)。在 \(Z,uX^2,vX\) 基上，\(16U/5=m' L+X'uX^2+Y'vX\)，其中 \(m'=16m/5,\ X'=a_0 x-1,\ Y'=a_0 y-1\)。两个低基向量各自平方零、乘积为 \(-Z/b\)。写 \(C,D',E'\) 为该向量三次积的坐标，\(P_0=X'Y'=a_0^2 b/2-a_0 T_0+1\)。必须有
\[
\begin{split}
 F_0&=(T_0-b)m'^2+2(ba_0-T_0)m'+2P_0=0,\\
 H_0&=D'+E'-T_0 C\\
    &=(2-T_0)m'^3+3m'^2(a_0T_0-2)
       -2P_0((a_0T_0-2)-T_0(3m'+(a_0T_0-2)/b))/b=0 .
\end{split}
\]
若 \(x\ne y,\ m'\ne0\)，还须
\(K=(-b m'^2+(2b+T_0)m'+2ba_0-2T_0)=0\)，因为 \(m'K=F_0-b(yD'-xE')/(y-x)\)。

**斜向守卫。** 记 \(f=(T_0-b)^2F_0,\ h_0=b^2(T_0-b)^3H_0,\ k_0=(T_0-b)K\)；按 \(m'\) 取结式
\(A_H=\operatorname{Res}(f,h_0)/(T_0-b)^6,\ A_K=\operatorname{Res}(f,k_0)/(T_0-b)^2\)。
要求
\[
 \deg_{T_0}(A_H,A_K)=(15,8),\qquad
 \gcd(A_H,A_K\cdot(T_0^2-2b))=1,                                           \tag{4}
\]
其中 gcd 第二项指 \(A_K\) 与二次式的**乘积**。脚本检验确为多项式且 \(b=5/8\) 满足。故排去 \(x=y\) 及所有 \(m'\ne0\)。剩 \(m'=0,\ X'Y'=0\)，即 J44AF §3 六个单方向：以 \(X'=0\) 为例三次式
\(6x^3-(2+8b)x^2+5bx-b\) 的根，\(Y'\ne0\)；另一族对换。按 (1)，各单且互不相交。

这些方向各交长二。说明如下：按原基令 \(p=X^2,n=X\) 或反过来，令 U 在该点沿 n，W 的 p 分量非零。线性映射
\[
 V_*\mapsto \big(B_L(W,V_*),\ (U*V_*)\bmod W\big)                      \tag{5}
\]
可逆，因为 n 乘法的像为 \(\langle Z,n\rangle\)、核为 \(\langle n\rangle\)，而 \(B_L(W,n)\ne0\)。故可把三行解为 \(X_*\) 等于 \(O(t^2)\) 的向量，其二阶系数落在 n 方向（后两行右端为 \(O(t^3)\)）。在 n 和 Z 两分量中，\(U*U\) 对 m 与 \(S^h\) 的 p 分量有可逆主元，后者对角参数为单根。消去后这两个量均 \(O(t^2)\)，故 p 分量的 \(U*U\) 至少四阶。余下二阶系数是 \(\mathcal B^h_p\) 在该点的值，由 J44AF §3 的三次式结式非零。这样实方向一律偶贡献；没有把一对非实方向计成两个实解。

## 4　两条轴：第一次吹起与横向支

若 \(d=0\)，有 \(rs=0\)，用存活的系数定为 1。记
\[
\begin{array}{c|ccccc}
 &p&n&U_0&V_0&g\\\hline
 r=1&X^2&X&u&v&l-B\\
 s=1&X&X^2&v&u&1
\end{array}
\]
本节的 n 是基向量，\(U_0,V_0\) 为标量。故
\(L=Z+U_0p+V_0 n,\ W=dZ+p+b_1 n,\ b_1=h(d^2+\delta t^2)/2\)，
取两测试方向 \(p-b_1n,\ Z+hd n\)。在轴点 \(t=d=0\) 时 \(c=S^h=0\)，由第一行 \(m=0\)。

局部取 \(d=zD_1,\ t=z^2\tau,\ m=z^2 M_1\)。有 \(c=O(d^3,t)\)。定义
\[
 x p+y n=S^h/z^2,\quad U'=M_1 L+xp+yn,\quad
 X'=X_*/z^4=U'*U'/q^2+\tau^2\mathcal B^h .
\]
沿用 J44AF §4 的两个低系数在 \(z=0\) 的值：
\[
\begin{array}{c|cc}
 &x&y\\\hline
 r=1&15D_1^2/16+3(c_0/v-k+A)\tau/8&-3g\tau/8\\
 s=1&15D_1^2/16+3v\tau/(8u)&-3\tau/8
\end{array}
\quad c_0=2kl-\chi-A v-B u .
\]
将 \(\mathcal R\) 除 \(3z^4/2\)、两项 \(\mathcal J\) 除 \(z^6\)。分别记为 \(R_*,J_p,J_Z\)，三式即
\[
 \begin{split}
 R_* &= X'_n+b_1 X'_p-hd X'_Z+\tfrac23\tau^2 I^h,\\
 J_e &= C_3(U',X',e)+q\tau H_1^h(X',e)-q\tau^3 I_e^h,
 \quad e=p-b_1n,\ Z+hd n.                                              \tag{6}
 \end{split}
\]
下标 \(Z,p,n\) 从此取**基坐标**。为核对阶数，以下各列的下界先在 \(D_1,\tau,M_1\) 有界时取，第二行指 \(D_1=1,\ \tau=O(z),\ M_1=O(z^2)\)。
\[
\begin{array}{c|rrrr|rrrrrr|rrr}
 &I&I_p&I_n&I_Z&H_{pp}&H_{pn}&H_{nn}&H_{pZ}&H_{nZ}&H_{ZZ}&
    \mathcal B_p&\mathcal B_n&\mathcal B_Z\\\hline
 1&3&4&4&4&1&1&1&1&1&1&2&2&2\\
 2&4&6&5&5&3&2&3&2&1&1&3&4&3
\end{array}                                                             \tag{7}
\]
H 栏表示 \(H_1^h\)。核对法：\(d,r,s,c,m\) 的物理权为 \(4,6,7,8,12\)。齐次项的物理权不足不得为一，也不能超量。按 J44AF (6) 及 §2 的次数差枚举，p、n 两个 \(\mathcal B\) 分量的物理权为 \(20-\deg p,20-\deg n\)；Z 分量的原 3 槽取 21，另两项来自 p,n。先扣 \(3mW\)（单独代回满足表），两行分别给 \((d,b_1,c,t)\) 阶 \((1,2,2,2),(1,2,3,3)\)。脚本核验这些支持。

于是初式就是 \(X'_n=0,\ U'*X'\parallel p,\ X'=U'*U'/q^2\)。若 \(M_1\ne0\)，按齐次性取 \(M_1=1\)，依次有 \(y=-V_0/2,\ x=-h/V_0,\ h=U_0 V_0/2\)，矛盾。故 \(M_1=0,\ xy=0\)，x,y 不同零。无 \(D_1=\tau=0\) 的射影方向。

**横向支 \(\tau\ne0\)**。取 \(\tau=1\)，有 \(x=0,\ y\ne0\)，\(D_1\) 的二次根按重数共二。和 (5) 一样，(6) 对 \(X'\) 整体可逆，改写的右端 \(O(z^3)\)，且 p 分量 \(O(z^4)\)（三阶项沿 n）。先用 n、Z 行，\(M_1,x\) 在所得局部商中均属 \((z^2)\)。在 \(z=0\) 先以 n 行消 \(M_1\)，Z 行正给上述二次式乘单位。p 行中 \(U'*U'\) 至少四阶。故剩 J44AF §4 同一主项：第一轴的 \(\mathcal B_p^h\) 为 \(-5z^2/8+O(z^3)\)，第二轴为 \(-5D_1^3z^3/2+O(z^4)\)，此时 \(D_1^2=-2v/(5u)\ne0\) 在例外面上。第一轴即使二次根重合，余式仍为 \(z^2\) 乘单位，另一行按 Weierstrass 除法给秩二，总长不变。

## 5　平行支和模二总数

取 \(D_1=1,\ \tau\to0,\ x\to a_*=15/16,\ y\to0\)。记 \(M=M_1\)（仅本节），\(V=V_0\)，\(c_*=-5V/(6g)\)。在 \(Z,p,n\) 三个测试方向，(6) 的三次型部分依次为
\[
 \begin{split}
 F_Z&=xX'_n+yX'_p-(hM+V x+U_0 y)X'_Z,\\
 F_p&=M X'_n+yX'_Z,\qquad F_n=M X'_p+xX'_Z .
 \end{split}
\]
用到的组合是 \(F_Z+hzF_n,\ F_p-b_1 F_n\)。且
\[
 q^2(X'-\tau^2\mathcal B^h)
   =(M^2-2xy/h,\ U_0 M^2+2xM,\ V M^2+2yM).
\]
在原点 \(J_Z\) 对 \(\tau\) 有主元：\(y=-3g\tau/8-5Vz/16+O((z,\tau)^2)\)，而 \(J_Z\) 一次项为 \(2V a_*^2 y/(hq^2)\)。故先解 \(J_Z=0\) 得 \(\tau=c_*z+O((z,M)^2)\)；\(R_*(0,M)=VM^2/q^2+O(M^3)\)。取 \(M=O(z^2)\) 时 \(X'_p=O(z^2),X'_n=O(z^4)\)；由 \(J_Z=0\) 和 (7) 有 \(X'_Z=O(z^4)\)，于是 \(y=O(z^4)\)。

再有三个具体首系数：
\[
 I^h/z^4\to5V/3,\quad H_{pp}/z^3\to 5V/4,\quad
 \mathcal B_n^h/z^4\to a_1 V,\qquad a_1=65/64.                            \tag{8}
\]
前两式由物理权仅取 \(d^4,d\,t\) 和 t（存活轴系数为一）；在 \(Y/D\) 的几何级数中依次为 \(5V+4g c_*\)，在 \(M_0/D\) 中为 \(-3g c_*/2\)。第三式由 J44AF (7) 取 \(-95V/64-3g c_*\)。这里 \(3mW\) 的 n 分量是更高阶。

将 \(M=z^2 w\) 代入 \(R_*/z^4\)，在 \(z=0\) 得 \(w(Vw+h a_*)/q^2\)。两根简单，且按前述二阶性（Weierstrass 预备）没有漏支。写 \(j=a_1+10/9\)，两支的首项为
\[
 M=M_2 z^2+\cdots,\quad M_2=-h a_*/V;\qquad
 M=M_4 z^4+\cdots,\quad M_4=-q^2 c_*^2 V j/(h a_*).
\]
后一支先有 \(M=O(z^3)\)，\(R_*\) 五阶项只留 \(h a_* z^2 M/q^2\)，故 \(M=O(z^4)\)。六阶时 \(\tau^2\mathcal B_n^h\) 与 \(2\tau^2 I^h/3\) 合给 \(c_*^2 V j\)；此处由 \(J_Z\) 有 \(X'_Z=O(z^6)\)。两支上 \(J_Z\) 的最低阶均给 \(X'_Z\sim X'_n/V\)。具体地，
\[
\begin{array}{c|ccc}
 &X'_p&X'_n&X'_Z\\\hline
 M_2&2a_*M_2z^2/q^2&VM_2^2z^4/q^2&M_2^2z^4/q^2\\
 M_4&2a_*M_4z^4/q^2&a_1 c_*^2 V z^6&a_1 c_*^2 z^6
\end{array}
\]
表列首项。由 (6)–(8) 余下的 \(J_p\) 为
\[
 \begin{array}{c|c}
 M_2&\displaystyle z^6\,\frac{5a_*M_2}{2q^2}(-h M_2+q c_* V)+O(z^7)\\[2pt]
 M_4&\displaystyle -z^8\,\frac{h a_* c_*^2}{2}
   \left(a_1+\frac{5q c_* V^2 j}{h^2 a_*}\right)+O(z^9).
 \end{array}                                                            \tag{9}
\]
核对时三次型即 \(M(X'_n-b_1 X'_p)+(y-b_1 x)X'_Z\)，其余在所列阶数仅留 \(q\tau H_{pp} X'_p\)。于是用下面的**两轴守卫**，每轴都要两项非零：
\[
 h^2 a_*+q c_* V^2\ne0,\qquad h^2 a_* a_1+5q c_* V^2 j\ne0.              \tag{10}
\]

**可选性。** 任一 Y，取 \(u=-z_0^2,\ v=z_0^3,\ q=1\)，\(z_0\) 充分大。J44AF §1 给 \(h/z_0^5\to-5/8,\ K_0/z_0^8\to1297/245760,\ (l-B)/z_0^3\to5/8\)。所以 \(b\to5/8\) 满足 (4)，两轴 \(q c_* V^2/h^2=O(z_0^{-4})\) 满足 (10)。参数紧集上可一致取大。

**局部交长如何折算。** 只在实无穷点的复解析邻域工作。两轴先令 \(t=T_1^2,m=N_1^2\)，最后除四（有限自由扩张）。此时三式普通阶 \(4,6,6\)，首式的射影公共零点有限。吹起原点得基数 \(4\cdot6\cdot6\) 加除幂后各交长：在两个六次式中取一般线性组合使它的首式与四次首式互素；两式交曲线重数 \(4\cdot6\)，严格变换无例外曲线分量。在每条正规化支上，另一个六次式多出的阶数是六倍极大理想阶，按泛重数加总即得；与 J44AF §4 同理。上面的局部检查亦排除了通过原点的公共曲线。横向图 \(T_1=1\)，\(M=N_1^2\) 再乘二，\(D_1\) 按重数共二，故除四后两轴分别增加 2、3。平行图 \(d/z=1\)，\(\tau,M\) 均从平方代回，乘四再除四；按两支加 \(6+8\)。于是局部复交长
\[
 r=1:\ 36+2+6+8=52,\qquad s=1:\ 36+3+6+8=53 .
\]
斜向各长二。各实孤立零点的局部实度模二等于此复长模二：作一般小实常数扰动，复交长守恒且非实根共轭成对。

**一致边界与度。** 在任一允许的极限参数附近，轴点仍是原轴点且上述局部长不变；斜向单方向连续延续，局部长亦不变。取互不相交的复小球，局部交长守恒，全额已被这些无穷点占用，不可能有仿射根进入。这里的结论仅需实赤道点附近的复图，未把 \(\sigma=0\) 的复中心假装不存在。两盖的统一界与紧性给：任何 (1) 内的紧参数族，可一致删去 \(|t|<\epsilon\)，不删实际有限根；还可在 \(|t|=\epsilon\) 使三行同零不发生。于是仿射实根在统一紧域中。平移 \(p\) 即得共同读出的 proper 性。总柱模二度零，扣掉赤道奇数度，余下两叶**总模二度为一**。仿射根即使不是孤立或正则，也由相对度得到非空。

## 6　一次共同域内的 B/C 检验

固定**同一个**完整 Y，取 (1) 内闭旗球 \(B^3\)，球心 \(\phi_0\)。用 §5 把两张叶同时截断；也可按每叶 \((d,\log|r|,m)\) 取统一充分大盒 K，两个盒不粘合。\(w\) 表示这些叶坐标，\(\phi=(A,B,q)\)。人工边界上 \(\mathcal L\ne0\)（向量不全零）。对 \(a\in\{\xi,\zeta,N_*\}\)，\(N_*=\phi-\phi_0\)，取
\[
 D(a)=\deg_2(\mathcal L,a;\ B^3\times K,\ 0).
\]
若旗边界的某个混合点已有缺陷零，就已经得到对应的原图；否则这三个度全有定义，\(D(N_*)=1\)，因为只取球心的混合度。对任意两项有
\[
 D(a)+D(b)=\deg_2\big(\mathcal L,(1-\lambda)a+\lambda b;\
         \partial B^3\times K\times[0,1],0\big).
\]
这是直线同伦总边界模二度为零；人工边无贡献，端面无角点零。故若 \(\xi,\zeta\) 两向量在边界混合点上**相反共线**的右式为奇，球内至少一原图命中。若其中任一与 \(N_*\) 的右式为偶，该缺陷在球内必归零。右端按相对度，只有横截时才直接数点。特别同靶没有 B、C 时，每个允许球上，两缺陷各自与径向相反的事件都必须奇，而两缺陷彼此相反的事件必须偶。**尚未证明这些必要条件必然冲突。** 这不是把两张图的有序逆个数混加，也不判断单纯净度为零的房间是否为空。

## 7　复验

沿用 [J44AF](../J44AF/README.md) 的 (5)–(7) 与 §3、§4 明列的低阶主项，可先复跑该页。附脚本独立检查 (4) 的结式、(7) 的权支持、(8)–(10) 的主项和两轴算术。可选交叉用 [固定合成版](https://github.com/nuodeng33/open-math-lean-studies/tree/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32) 的有序 B、C 与两种混合表达式，各 12 组精确有理核对和低槽平移。交叉只核代数，不拿样本证全称。经典论证，非 Lean。

~~~sh
python3 -B verify-mixed-real.py
PYTHONPATH="$D/synthesis:$D/a_exchange/boundary_chart:$PYTHONPATH" python3 -B verify-mixed-real.py --cross
~~~
