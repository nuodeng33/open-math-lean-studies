# 87　五枚旧负轴保持全额，第六枚达到 436436 / 1000000

承[第 85](./85-two-rows.md)–[86 份](./86-powers-wit.md)及[第 79](./79-crossed-Fourier.md)–[81 份](./81-beyond-five.md)。以下给真实下界，不主张最优。前两份是几何手证，本份的陈表及严格算术另有 [有理脚本](./grow8power-cert.py)。实际张量重数很大，计算次数由原十六字母外代数的最高次数截断，和重数的量级无关。

## 一　平衡正向和对偶

每块 $B_0$ 上记主册的纯环面及八列为 $W,M_i$，按[第 79 份](./79-crossed-Fourier.md)归一为 $W_0=1,(M_i)_2=P_i$。$m=3\sqrt2/8$，$\epsilon_i$ 为三正五负。用 $M_i^{[0]}$ 和 $M_i^{[2]}$ 分别表示环面实次数模四余零或二的部分。每个 $M_i$ 已带有一份未写出的曲面二式，故对偶对前者变号，后者不变，而 W 不变。

在[第 86 份](./86-powers-wit.md)的两块中，每块使用 $n/2$ 份直接及 $n/2$ 份对偶。提出[第 86 份](./86-powers-wit.md)二式倍率 k 后，在每块写
$$
 \begin{aligned}
  B_n&=W^n,\qquad N_i=n W^{n-1}M_i^{[2]},\\
  Z_n&=\frac9{64}W^{n-2}\sum_i\epsilon_i
         \left(\binom n2 (M_i^{[2]})^2-\frac n2(M_i^{[0]})^2\right),\\
  V_n&=-m\sum_i\frac{\epsilon_i}2 \Xi_i N_i .
 \end{aligned}
$$
这里 $9/64=m^2/2$。两种不同余数的交叉项因正负平衡恰相消，两个变号项的无序对系数由 $\sum\alpha_j=0,\sum\alpha_j^2=n$ 给出。记左右两块为 $x,y$，则初始稳定张量项的每秩陈表为
$$
 (1-\tau_0p_X)B_n(x)B_n(y)
 + V_n(x)B_n(y)+B_n(x)V_n(y)
 +p_X\left(Z_n(x)B_n(y)+B_n(x)Z_n(y)+
               \tfrac9{64}\sum_i\epsilon_i N_i(x)N_i(y)\right).
$$
其中 $\tau_0\le3n$。

按[第 79 份](./79-crossed-Fourier.md)用 $y'=Ry$ 改写，$R(B_n)=B_n,R(Z_n)=Z_n,R(N_i)=\epsilon_i N_i$。在各环面外幂用标准正交字内积，记
$$
 \mathcal I_t(J,K)=\sum_{a\ {\rm even}} (-1)^{a/2}t^a
                               \langle J_a,K_a\rangle .
$$
写
$$
 \begin{aligned}
 A&=\mathcal I_t(B_n,B_n),\\
 C&=2\mathcal I_t(B_n,Z_n)+\frac9{64}\sum_i\mathcal I_t(N_i,N_i),\\
 H&=\frac18\left(\mathcal I_t(\Lambda_{P_1}N_1,B_n)
                                  +\mathcal I_t(\Lambda_{P_1}B_n,N_1)\right).
 \end{aligned}
$$
$\Lambda_{P_1}$ 表示外乘 $P_1$ 的欧氏伴随。[第 80 份](./80-crossed-coefficients.md)第 1 节的掩码展开在本节给下表。省略 $(1-\tau_0p_X)$ 和 $V_n$ 中的曲面二式共同系数，只把点行最后的括号记为 $\mathcal C$。下标为收缩后环面实次数。
$$
 \begin{array}{c|cc}
      \mathcal R_t=\exp(t\Lambda_D)&0&2\\ \hline
    B_n(x) B_n(y)& A&A'D/16\\
    N_i(x) B_n(y)+ B_n(x)N_i(y)&0&H\mathcal P_i\\
    \mathcal C &C&C'D/16
 \end{array}                                                       \tag{1}
$$
这里主张 (1) 用在下文指定的 n，脚本在该 n 把全部二式系数作多项式精确比对。常数项是 $\mathcal I$ 展开。二式项除[第 80 份](./80-crossed-coefficients.md)的 $I=J$ 和 $|I\triangle J|=2$ 外没有其它可能。A、C 行的 D 分量亦直接由常数项对 t 求导并除以 $\|D\|^2=16$ 给出。H 的分量由第一枚 $P_1$ 在左块的配对除以八给出。脚本还验证其余全部系数，$W^n$ 只用 $(W-1)^j,j\le4$。

由 (1)，D 卷积后沿用[第 80 份](./80-crossed-coefficients.md)的居中 Mukai 行 $M,D_*$，有
$$
 M_2=-k\,mH\gamma_{8,\oplus}/A,\qquad
 (D_*)_2=k\,dD,\quad d=\frac1{16}(C/A)',\qquad
 (D_*)_0=1-\tau_0+C/A .
$$
曲面均值零，环面均值 $k A'D/(16A)$ 守住原八面。$D_*$ 中纯点费用乘纯表的一项正好在扣中心时消去。

## 二　一个有理算术见证

令
$$
  n=10^6,\qquad b=1144,\qquad \nu=3/2+4b^2=10469891/2 .
$$
对[第 86 份](./86-powers-wit.md)的秩二核，剩余曲面中心为 $\lambda$，平方长度 $\nu$，与原八向垂直。按[第 80 份](./80-crossed-coefficients.md)第 3 节及 [曲面输入 02](../KummerInput/02-transform.md)，返回原中心后，忽略共同正因子，原八列的系数是 $m H/A$，新列的相对强度平方为
$$
    \rho_*^2=\frac{4\nu d^2}{s^2 (mH/A)^2},\qquad
     0<s=\tau_0-1-C/A+\nu\le 3n-1-C/A+\nu=:s_{\max}.
$$
$s>0$ 由实际变换的非零向量丛秩给出，且回程只再乘共同正倍率。所有系数和上界均只需在一个正开区间成立。脚本在
$$
                     t^2=171897/10^{12}
$$
得到 $A,H,-d,s_{\max}$ 严格正，及
$$
    \boxed{\quad
       \rho_*^2\ \ge\ \frac{4\nu d^2}{s_{\max}^2(mH/A)^2}
          \ >\ \left(\frac{436436}{10^6}\right)^2
          \ >\ \frac4{21}.
        \quad}
$$
下界开方约 $0.4364364357525$。算术只用 $t^2$，由 $d=t\,\partial_{t^2}(C/A)/8$ 可知。该正平方根本身无须有理。由连续性，其邻域中可以先用[第 86 份](./86-powers-wit.md)选择有理 t，再作全部实际等源。此时严格不等式保持，$\tau_0$ 的选择不必连续。

## 三　实际有理装配

写 $q=436436/10^6$。在 $V=N\ominus U$ 上以负交型除二为内积，$N$ 为完整十九维负面，U 是旧五维负面。[第 81 份](./81-beyond-five.md)第 1 节的小表 $Q_*=\sqrt2\mathcal P$ 用于旧八轴，对任一有理 $w\in V$、$\|w\|^2=2$ 可用 $Q_*(w)=2D$。三正六负表示的真实有理分块照该节。归一到大表 Q 后可得
$$
          Q\bigl(\pi_{U_8}+\gamma w\langle\lambda,\cdot\rangle\bigr),
               \qquad |\gamma|=\frac{\sqrt2 |d| A}{s\,m H}\in\mathbb Q .
$$
这里已提出所有共同正因子和混合项的共同负号，新增位置的号可由 w 选择。新增项的算子长度是 $|\gamma|\sqrt{2\nu}=\rho_*$。因此
$$
                        \frac{q}{\gamma\nu}\lambda
$$
是半径 $\sqrt2$ 球中的有理内点。由[第 81 份](./81-beyond-five.md)及 [曲面输入 89](../KummerInput/89-explicit-gain.md)，V 有有理正交单位标架。过球面上一枚有理点和此内点作割线，另一交点及两权均有理。在共同真实中心 h 的有限稳定装配恰给 $Q(\pi_{U_8}+q\pi_{\mathbb R\lambda})$。

最后由第 77、81 份的零剩余中心反射闭路、正权有限平均及 [曲面输入 05](../KummerInput/05-mobile.md)，在[主册 520](../520-把一千零二十四行有理矩阵放在真实的复乘中心.md) 的大环面上可取两份实际零一陈稳定超全纯向量丛。分别按上述同一归一给
$$
       Q\bigl(\pi_{U_8}+\tfrac{q}{14}\pi_{N\ominus U}\bigr),
       \qquad
       Q\bigl(\pi_{P_+}+\tfrac{5+q}{19}\pi_N\bigr).
$$
第一份保持原八轴同步，第二份的统一系数为 $1359109/4750000$。伴随核回程、正权割线及最终反射都在提取以后才做，故费用的上界只用于第二节。结论仍距每个负轴全额一有差距，尚不能据此推出外部一般 K3 的对应。
