# 第三旗无界时两条单轴的统一极限

接 [B-THETA §5](B-THETA.md)。以 \(X_0,D_0\) 表该文 X,D。
本页排除所有余下单轴，允许 \(h,p,q,\ell,B-\ell\) 中有量趋零。
仍假定 \(H,Y_{29}\) 离零，\(\sigma=h\alpha\) 无界且绝对值趋无穷。
任取所需子列，不假定变量的增长速度恰好为单一幂。

## 1　同一张权表

按主轴选择新记号。使用 [B-GROWTH](B-GROWTH.md) 的平移正规势，
令 \(P',Q'\) 为 \(S',E'\) 对应的一次系数。

| 情形 | \(X,Y\) | \(S',E'\) | b | L | i |
|---|---|---|---|---|---|
| I | \(X_0,D_0\) | S,E | q | \(\ell\) | 1 |
| II | \(D_0,X_0\) | E,S | p | \(-1\) | 0 |

有 \(R=|X|\to\infty,\ u,\alpha=o(R),\
 Y=O(1+(|u|^2+|\alpha|^2)/R),\
 w=o(R^2),\ S',E'=O(R^2)\)。
令 \(N_0>0\) 满足 \(N_0^3\max(N_0,|b|R)=R^3\)。
取
\[
 N=\max(N_0,|u|,|\alpha|,\sqrt{|w|}),\quad K=\max(N,|b|R),
 \quad \eta=N/K,\quad \kappa=K/X,\quad \lambda=X^3/(KN^3).
\]
则 \(R^{2/3}\lesssim N=o(R),\ K=O(R)\)，三个参数均有界，
\(\eta\kappa\to0\)。再记
\[
 \xi=bX/K,\quad H_1=h\eta,\quad j=L\lambda,\quad
 \rho=i X^2/N^3=i\kappa\lambda .
\]
\(\max(\eta,|\xi|)=1\)，且 \(H_1,\xi\) 的极限不同时为零：
当 h 趋零时两个 p,q 均离零，故 \(\eta\to0\)。

在每个点把 X 的当下值当作固定单位，按
\[
 (u,X_{\rm var},Y,w,S',E',T,\alpha)
       =(NU,Xv,KNd/X,N^2 Z,XNs,KN^2 e/X,N^3 t,Na)
\]
取偏导后令 \(v=1\)。记 \(\epsilon=N/R\)。
\(U,Z,a,d\) 有界，\(s=O(1/\epsilon),\ e=O(R^3/(KN^2))=O(N)\)。
由第一商行，
\(d=H_1(U^2+Ua+a^2/6)/2+o(1)\)。
在下文的极限方程中
\[
 \max(|U|,\sqrt{|Z|},|a|,|\lambda|)=1.                               \tag{1}
\]

### 1.1 势与商的首式

除以 \(KN^6\)，正规势的系数与以下多项式的系数相差 \(o(1)\)。
这些公式中 \(U,v,d,Z,s,e,t\) 是七个独立变量。
\[
\begin{aligned}
 f&=7U^4-6U^2Z-3Z^2,\\
 g&=H_1(3U^2Z-2U^4)-5\xi U^3v-6vd(U^2+Z)+(j+\rho\xi)v^3,\\
 P_*&=\xi U^3(4U^2-5Z)+df+3jv^2(U^2+Z)
                   +\rho[-15Uv^2d+\xi v^2(3Z-9U^2/2)],\\
 Q_*&=vf-5\rho Uv^3,\\
 J_*&=H_1(24U^7/7-9U^5Z+5U^3Z^2+UZ^3)
      +\xi v(33U^6/2-17U^4Z-9U^2Z^2/2+Z^3)\\
    &\quad+8dUv(3U^4-U^2Z-3Z^2)+jv^3(4U^3/3+8UZ)\\
    &\quad+\rho[\xi v^3(-17U^3+8UZ)-5dv^3(5U^2+Z)+11(j+\rho\xi)v^5/10],\\
 F&=t(2se+g)-js^3/3+P_*s+Q_*e+J_*-3\rho v d s^2\\
    &\quad-H_1a(t^2-3U^6+7U^4Z-3U^2Z^2-Z^3)/2 .
\end{aligned}                                                         \tag{2}
\]
首商条件已用。对 \(r^0\)，三行依次按 \(\bar3,X,Y\) 方向用
\(KN^2, KN^3/X,XN^2\) 作单位。在 \(v=1\) 取首式，得
\[
\begin{aligned}
 R_0&=H_1(5U^3+12U^2a+17Ua^2/2+2a^3)+
       \xi(15U^2+15Ua+5a^2-sa)+d(18U+12a),\\
 R_X&=\xi(5U^3+15U^2a/2+5Ua^2+a^3)+(6U^2-a^2)d-3(j+\rho\xi)-ea,\\
 R_Y&=6U^2-a^2-sa .
\end{aligned}
\]
比例式即
\[
          R_0+H_1(U+a/2)R_Y=0,\qquad R_X-dR_Y=0.                     \tag{3}
\]
若 s 或 e 无界，只能逐系数使用。特别是第二式中 e 的系数精确为
\(-a\)，第一式中 s 的系数为 \(-a[\xi+H_1(U+a/2)+o(1)]\)；
第二式 s 的系数为 \(a(d+o(1))\)。
这些系数来自 \(r^0\) 对两横向量的精确斜率。

### 1.2　支撑和大变量估计

令 \(\theta=\theta_1-h\alpha/2\)，\(\theta_1=O(1)\)。
因 \(N=(\eta^2\kappa^3\lambda)^{-1},\
X=(\eta^3\kappa^4\lambda)^{-1}\)，把 \(b=\xi\kappa\) 代入，
按 \(\eta,\kappa,\lambda\) 的逆幂取三组权：
\[
\begin{array}{c|rrrrrrrrr}
 &u&X&Y&w&S'&E'&T&\alpha&b\\\hline
 \eta&2&3&2&4&5&4&6&2&0\\
 \kappa&3&4&2&6&7&5&9&3&-1\\
 \lambda&1&1&1&2&2&2&3&1&0
\end{array}
\]
[b_theta_weights.py](b_theta_weights.py) 从原商和正规势出发，
核对按指定单位除去后均无负幂。分别取 \(\eta=0\) 与 \(\kappa=0\)
得到 (2)–(3)，因为 \(\eta\kappa\to0\) 已穷尽。
程序将三元常数、两旗当符号，L 值由表直接选取。

为处理无界量，另把归一化势的三次、二次横向项单独保留。
除 \(-js^3/3\) 外，三次项依次为
\(O(R/N^2)s^2 e\)（I）或 \(O(K/(RN))s e^2\)（II），
以及 \(O(K^2/R^3)e^3\)。二次项是
\(CR^2s^2/(KN^4)\) 或 \(C K e^2/(R^2N^2)\)。
解上 \(C=O(N^2)\)，求导用 \(C_z=-s_*\)。
由这些界、\(|s|\lesssim R/N,\ |e|\lesssim R^3/(KN^2)\) 得
\[
 |ts|=O(1+|s|+\epsilon|e|),\qquad |te|=O(1+|s|^2+|e|).                \tag{4}
\]
例如 \((R/N^2)|s|\lesssim R^2/N^3=O(1)\)，
\(K^2 |e|/R^3=O(K/N^2)=O(\epsilon)\)。
当 t 有界，T 行还给 \(se=O(1)\)。

## 2　t 与另外两量

### 2.1　t 无界

由 (4) 先得 \(e=O((1+|s|^2)/|t|)\)，代回并用
\(\epsilon s=O(1)\) 得 \(s,e\to0\)。
T 行除 t 给 \(H_1a=0\)，d 行除 t 给 \(Z=-U^2\)。
U 和 v 行除 t 即 \(g_U=g_v=0\)。
若 U 留首阶，则
\[
  H_1\ne0,\qquad a=0,\qquad
    \xi=-4H_1U/3,\qquad j=-20H_1 U^4/9,\qquad \rho=0 .
\]
确实 \(d=H_1U^2/2\)，U 行给 \(20H_1U+15\xi=0\)，
而 \(H_1\ne0\) 迫 \(\kappa=0\) 于极限。
此时必须处理 Z 行中无界的 t。
由 [B-HZERO (1)](B-HZERO.md) 及 T 行，含 t 项精确为
\[
 \frac{T G_w}{K N^4}
   =\frac{2SE+G}{KN^3}\left(\frac{b_0}{N}-3hU-\frac{\sigma}{2N}\right)\frac1h.
\]
h 离零，极限为 \(-3U g\)。于是 Z 行除以 \(H_1U^5\)
得 \(-64/9-3(-5/9)=-49/9\)，矛盾。

因此 \(U=Z=0\)，v 行给 \(j+\rho\xi=0\)。
若 \(a\ne0\)，则 \(H_1=0,\ |\xi|=1\)，(3) 的首行给 \(5\xi a^2=0\)，矛盾。
所以 \(a=0\)，\(|\lambda|=1\)。
这只能在 I 且 \(B-\ell\to0\) 发生，因为 \(j+\rho\xi=(L+ib)\lambda\)。
此时 b 离零，\(N\asymp R^{2/3}, K\asymp R\)，恰落在
[B-THETA-BELL (1)](B-THETA-BELL.md) 的排除范围。

### 2.2　t 有界而 s 无界

现在 \(e=O(1/|s|)\)。由 s 行及 (4) 的计算，\(j s^2=O(1)\)，故 \(j\to0\)。
d 行除 s，二次项来自 \(C_z\)，在 I 为 \(-3\rho s(1+O(1/R))\)，II 为小量。
其余项有界，故 \(\rho s=O(1)\)，特别 \(\rho\to0\)。
两者合起来给 \(\lambda s=O(1)\)，因为 L 趋零时必为 I 且 q 离零。
因此 U 行除 s 时二次项至多 \(O(\epsilon|\lambda s|)=o(1)\)。

若 \(\xi\ne0\) 且 \(\rho s\) 可能有非零极限，必有 \(L\to0\)：
否则 \(j s^2=O(1)\) 已给 \(\lambda s\to0\)。
这一例有 \(\kappa\) 离零，\(H_1=d=0\) 于极限，
Z 行除 s 给 \(U=0\)。
其它情形有 \(f=0\)，U,Z 行除 s 即
\(\partial_{U,Z}[\xi U^3(4U^2-5Z)+df]=0\)。
若 \(U\ne0\)，取 \(U\partial_U+2Z\partial_Z\)，
\(f=0\) 与 \(4U^2=5Z\) 不相容，故 \(\xi=0\)。
又 \(f_Z\ne0\) 迫 \(d=0\)。
此时 \(H_1\ne0\)，\(U^2+Ua+a^2/6=0\)，
而 (3) 第一式除 s 给 \(aH_1(U+a/2)=0\)，矛盾。

若 \(U=Z=0\)，前述权界已给 \(\lambda=0\)，故 \(a\ne0\)。
两比例式除 s 给 \(\xi+H_1 a/2=d=0\)，
与 \(d=H_1a^2/12\) 及 \(H_1,\xi\) 不同零冲突。
最后只余 I，\(\ell\to0,\ U=0,\ |Z|>0\)。
这时 \(\rho s\sim-Z^2\)，即 \(S\sim-w^2/X,\ N=O(R^{3/4}),\
R^{2/3}=o(N)\)。写 \(U_0=1+|u|\)。
按 [B-H-AXIS §4](B-H-AXIS.md) 同样的两个比例式，有
\[
 |\alpha S|=O(U_0^2 R+R^2),\quad
 |\alpha|=o(U_0+\sqrt R),\quad T=O(R^2),\quad SE=O(R^3+U_0^3R).
\]
为核对 \(\theta\) 的影响，第一式中 \(\alpha^2 R\)
可由 \(\alpha=O(N), |S|\gg RN\) 吸收；T 界来自
\(t=O(1/|s|)\) 及 \(N^3/|s|\asymp R^2\)。
T 行中 \(\sigma T=O(NR^2)\)，
\(G_w w=O(N^4)=O(R^3)\)，而在 \(w=0\) 处 G 的四次项不随
\(\theta\) 改变。于是 \(\alpha E=o(R^2+U_0^3)\)。
第二比例式仍迫 \(5u^3\sim3X^2\)。如该节，
\(E=o(R^{4/3}),\ Y=O(R^{1/3}),\
P_w=o(R^2),\ Q_w=O(R|w|),\ J_w\sim3qXw^2\)。
因为 \(T G_w=O(R^{10/3})=o(R|w|^2)\)，仍与 w 行冲突。

### 2.3　t 有界而 e 无界

此时 \(s=O(1/|e|)\)。U、Z、v 行除 e 后仅余 \(Q_*\) 的三个偏导。
二次项对 II 的两条非零贡献除 e 后至多
\[
 O(K|e|/R^2)=O(R/N^2)=o(1).
\]
这里 \(C_u=O(N)\)，对 X 求导为 \(O(1+N^2/R)\)，
大坐标的单位为 X。故 \(Z=-U^2,\ 40U^3-5\rho=10U^4-15\rho U=0\)，
即 \(U=Z=\rho=0\)。
由 (3) 第二式 \(ae=O(1)\)，所以 \(a\to0\)，且 \(|\lambda|=1\)。
此时 L 非零，因为 I 且 \(L\to0\) 会使 \(\kappa\) 离零，和 \(\rho=0\) 冲突。
T 行和 (3) 第二式给 \(2se\to-j,\ ae\to-3j\)。
于是
\[
                  S'\sim \alpha X/6,\qquad E'\sim-3L X^2/\alpha .      \tag{5}
\]
这一例的再次伸缩见 §3。

## 3　e 无界后的第二尺度

这一步不用实正定性。用
\[
 M=\max\{|u|,|\alpha|,\sqrt{|w|},R^{2/3}\ (\mathrm{I})
                        \text{ 或 }\sqrt R\ (\mathrm{II})\}.
\]
已经有 \(M=o(N)\)；I 用 \(\rho\to0\)。故
\(M^4/R^3\to0,\ bM^3/R^2\to0\)。
有 \(|Y|=O(M^2/R),\ \theta=O(M)\)。

先排 II 且 \(M=O(\sqrt R)\)。这时 \(E'\) 为原 S，模至少为 \(R^{3/2}\) 阶，
\(S'=O(R^{3/2})\)，由 \(S'\) 行有 \(T=O(|E'|)\)。
确实 \(P'=O(R^3)\)，横向低次项至多 \(O(|E'|^2)\)。
而 \(G_Y,P'_Y,Q'_Y=O(R^2)\)，\(J_Y=O(R^{7/2})\)。
Y 行仅余 \(C_Y(E')^2\sim-3X(E')^2\)，矛盾。

余下有 \(\sqrt R=o(M)\)。恢复原量后另作一次伸缩，记
\[
 u=MU,\quad w=M^2 Z,\quad S'=XM s,\quad E'=LX^2 e/M,\quad
 T=M^3t,\quad \alpha=Ma,\quad r=iX^2/M^3,\quad X_{\rm var}=Xv .
\]
由 (5) \(s\sim a/6,\ e\sim-3/a\)。
把势除 \(L X^3 M^3\)，对 \(U,v,Z\) 的系数按横向次序有
\[
\begin{array}{c|l}
 \text{被除量}&\text{首式}\\\hline
 G/(LX^3)&v^3\\
 P'/(LX^2 M^2)&3v^2(U^2+Z)\\
 Q'/(X M^4)&vf-5rUv^3\\
 J/(LX^3 M^3)&4U^3v^3/3+8Uv^3Z+11rv^5/10 .
\end{array}
\]
这里 \(f=7U^4-6U^2Z-3Z^2\)。
核验方式为固定 \(M=R^\tau\) 的两端点和一个折点。
在 \(\tau=1/2,2/3,3/4\) 按
\((u,X,Y,w,\theta,b)\) 分别取
\((1,2,0,2,1,0),(2,3,1,4,2,0),(3,4,2,6,3,-1)\)，
首组只用于 II。各系数的上界指数分段仿射，第二组达到上界的余项
全含 b，此时 b 有 \(o(\min(1,R^2/M^3))\) 的界；
严格低于第二组上界的项由 \(\sqrt R\ll M\ll R^{3/4}\) 保证消失。
见 [权表脚本](b_theta_weights.py) 的 `secondary</BT>。
取极限的势为
\[
 F_2=-s^3/3+3s v^2(U^2+Z)+e v(f-5rU v^2)
        +4U^3v^3/3+8U v^3 Z+11rv^5/10+t(2se+v^3).                    \tag{6}
\]
S' 行给 \(|T|=O(M^3+|E'|)\)，因为 \(P'=O(R^2M^2)\)，
\(|E'|\gtrsim R^2/M\)。

若 a 离零，所有新变量均有界。代入 \(s=a/6,\ e=-3/a\) 后，
对 \(U,v,Z,s,e\) 的五个偏导须为零（仍先求导）。
把 a 归一为 1，给 \(U,Z,t,r\) 权 \(1,2,3,3\)。
[b_theta_critical.py](b_theta_critical.py) 核验五式的有理 Gröbner 基为 \([1]\)。

若 \(a\to0\)，则 \(|e|\to\infty\)。由 T 界，\(t/e\to0\)，因 \(R^2/M^4\to0\)。
U,Z,v 三行除 e 后只余 \(v(f-5rUv^2)\) 的偏导。
确实二次项在 II 除 e 后为 \(O(|E'|/(RM^2))=o(1)\)，
在 I 则有界后除 e；纯三次项不读这三量。
因此 \(U=Z=r=0\)，同 §2.3；与 M 的定义矛盾。

## 4　s,e,t 均有界

这时取 (2) 的七个偏导和 (3)。
若 \(H_1=0\)，则 \(\eta=0,\ |\xi|=1,\ d=0\)。
除势以 \(\xi\)，将 \(e,j\) 换为 \(e/\xi,j/\xi\)，
把 \(\rho\) 当作该文的 r，七行恰为 [B-H-AXIS §2](B-H-AXIS.md) 的首式。
故 \(U=Z=0,\ j+\rho\xi=0\)。
若 a 非零，(3) 将迫 \(s=5a,\ e=\xi a^2\)，违反 T 行 \(se=0\)。
故 \(a=0,\ |\lambda|=1\)，只余 I 且 \(B-\ell\to0\)。
在此 \(\rho\ne0\)，d、U 两行给 \(s=e=0\)，再次由
[B-THETA-BELL](B-THETA-BELL.md) 排除。

若 \(H_1\ne0\)，必有 \(\kappa=\rho=0\)。
把 \(d,e,\xi,j\) 各除以 \(H_1\)，势除 \(H_1\)，使 \(H_1=1\)。
在 \(v=1,d=(U^2+Ua+a^2/6)/2\) 代入前对七个变量取偏导。
用权 \((U,d,Z,s,e,t,\xi,j,a)=(1,2,2,1,3,3,1,4,1)\)，
\(U=1\) 与 \(U=0,Z=1\) 两片各自的九行都生成单位理想。
剩 \(U=Z=0\) 时若 \(a=0\)，由 (3) 得 \(j=0\)；
此时 L 不为零，故 \(\lambda=0\)，违反 (1)。
令 \(a=1\)，[有理消元](b_theta_critical.py) 给
\[
      t=j=0,\qquad s(s-6)(s-5)=0,\qquad
      e=-(s-5)(s-6)/60,\qquad \xi=e-s/12 .
\]
这里验算四个等式及 \(se=0\) 的残差平方在理想内，只推断零点集合。
于是有三个残余角，必有 \(\lambda\to0\)。
[下一页](B-THETA-CORNERS.md) 给出三个角各自的矛盾。
本证明与脚本是经典证明和精确代数核验，非 Lean。
