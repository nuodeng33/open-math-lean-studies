# 四次根墙附近的五个提升判据

用 [四次根页](QUARTER-JUMP.md) 的 \(Y=S^2+R,\ S=[\sqrt Y]_+\)。
本页给出墙附近实逆的充分条件。写
\[
 X_0=S_{14},\quad s=S_{13},\quad J=S_{11}-3X_0s/4,\quad
 \tau=R_{15},\quad d=-8[v^9]\sqrt{v^{16}S(1/v)} .
\]
墙指 \(d=0\)。下述各量在墙上计算，令
\[
 h_i=[v^i]\sqrt{v^{16}S(1/v)},\qquad D=h_{10},\quad C=h_{11},
 \qquad E_*=h_{13}+(X_0 C+sD)/4 .
\]
当 \(\tau\ne0\) 时，还用
\[
 F=-\tfrac12[v^9]\frac{v^{16}R(1/v)/\tau}{\sqrt{v^{16}S(1/v)}} .
\]
这就是四次根页的 \(f'(0)\)。固定其余平方根及余式标签时 d 对
\(S_7\) 的斜率为 \(-4\)，故可以用 d 作横坐标。

## 1. 结论与量词

前四条判据中，每一条满足条件时均给该墙点的一个**全系数开邻域**，
其中指定侧的**每个目标**都有至少两个有序正则实 A 真逆。
最后一条按 §5 的守卫说明理解。这里说的侧都不含墙本身。
同一组严格条件的紧集上可以用有限子覆盖。未给出对无界标签一致的厚度。

|节|墙点条件|保证的侧|
|---|---|---|
|§3 一次主导|\(JD\ne0\)|\(\operatorname{sgn}d=\operatorname{sgn}(JD)\)|
|§3 二次主导|\(JsC\ne0\)|\(\operatorname{sgn}d=-\operatorname{sgn}(JC/s)\)|
|§4 小半差|\(\tau sCD(sF-2C)\ne0\)|\(\operatorname{sgn}(d\tau)=\operatorname{sgn}(F-2C/s)\)|
|§5 有限位移|通过 (12) 的实根及守卫|\(\operatorname{sgn}(d\tau)=\operatorname{sgn}(F-2(E_*+Cp)/r_0)\)|
|§5 无穷位移|通过 (13)–(14) 的实根及守卫|两侧均有正则 J14 多项式图逆，补 (16) 后两侧全部有正则真逆|

**特别地，若 \(J\ne0,\ sCD>0\)，则两个大半差分支已经保证两侧全部有正则真逆。**
这两条不要求 \(\tau\ne0\)。若 \(sCD<0\)，前两条只给同一侧。
其余判据有时能补上另一侧。未证明所有一般墙点的两侧均有真逆，
也没有把某个判据失效解释为缺口。整张墙的闭包结论已由四次根页证明。

## 2. 通用行与坐标

以 [H 过零页 §1](H-ZERO.md) 的七行为起点，第三号行已减去前两行的相应倍数，
不做该页 (1) 的额外变形。第七号行记为互补行 \(\widehat E_6\)，
全程从 0 数起。以下先取物理伸缩
\[
 S_i\leftarrow \rho^{16-i}S_i,\quad R_i\leftarrow \rho^{32-i}R_i,
 \quad (a,b)\leftarrow(\rho^2a_{\rm raw},\rho^3b_{\rm raw}).
\]
在这一套坐标中再用振幅 \(\alpha\)，令
\[
 \begin{gathered}
 (K,u,w,\ell,g)=(\alpha\epsilon,\alpha U,\alpha W,\alpha L,\alpha^2 G),
 \qquad \delta=\alpha\epsilon^3,\quad r_j=\rho^{32-j}R_j/\alpha,\quad r=r_{15},\\
 K_{\rm raw}=\rho^{-8}\delta/\epsilon^2,\qquad
 p=\rho^2X_0-4a,\quad q=\rho^3s-4b,\quad T=\rho^5 J+3pq/4.
 \end{gathered}                                                       \tag{1}
\]
此处 L 是 \(\ell/\alpha\)；H 过零页的 L 除以 \(\alpha\) 在这里写作
\[
 \Lambda=TL-\epsilon B/2-r/2,\qquad
 B=\operatorname{res}(S_{\rm phys}/e^2),\quad e=X^4+aX^2+bX,\qquad
 M=\Lambda-qU-pW .
\]
八行分别除以 \(\alpha^{2,3,3,3,5,5,5,5}\)，
再把 \(\alpha\epsilon^3\) 写成 \(\delta\)，得到
[上游八行](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a_uniform_axis.py)
`E`。以下仍称 \(E_i\)。当
\[
 K_{\rm raw}>0,\quad UWM\ne0,\qquad
 P_L=2UWT+M\Lambda,\quad P_p=2UWT+2M(qU+pW)+3M^2                       \tag{2}
\]
中两个 P 都非零时，可以按 H 过零页逐门回读。
前七行中第六号行与互补行在 \(UW\ne0\) 时可互换。
回读对目标局部解析就给 [J14 §2](../J14/README.md) 的原图右逆，
同维故正则。末门半差取两号，得到两个有序提升。

[精确脚本](quarter_lifts.py) 从上述八行重算下文的有限阶系数。
在每个隐消元中，未知量的第 n 阶由低阶余量乘同一零阶逆矩阵的负值得到，
并代回核对。每次除以小量之前，低于所除次数的系数均在相应参数下恒零。
原方程是多项式，隐消元在可逆主元上实解析，因而所用有限阶计算给出
真实解析方程的首项。所有展开都允许其它标签在墙点附近同时改变。

## 3. 两个不读余式的侧别

取 \(L=1\)，以
\[
 \mathcal P=\big\{(2G-2-\delta)E_5-
       (2G(G+1)-\delta(G-4)/2)(pE_2-qE_1)\big\}/\epsilon
\]
替换第五号行。分子整除 \(\epsilon\)，且 \(2G-2-\delta\) 在中心为 \(-2\)。
这沿用上游的[一次](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-linear-quartic.md)
与[二次](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-quadratic-quartic.md)
位移图。下文用 \(k\) 表 \(\delta\) 的首系数，它在这两图中都允许负号。

**一次主导。** 置
\[
 b=1,\quad p=\rho^5 P,\quad \epsilon=\rho^5 e_0,\quad
 \delta=\rho^{15}k,\qquad d=\rho^6 d_1 .
\]
先把 r 作为独立变量，用 \(E_0,E_1,E_2,\mathcal P\)
在 \((U,W,r,G)=(0,-2,0,0)\) 解这四个量，主元矩阵可逆。
此处 \(r_j=\rho^{32-j}e_0^3 R_j/k\) 对 \(j<15\) 原样保留。
得到
\[
 U/\rho^5\to P/2-e_0,\quad r/\rho^5\to J-P .
\]
补上 \(r=\rho^{17}e_0^3\tau/k\) 除以 \(\rho^5\)，先得 \(P=J\)。
第 7、4、3 号行均可除以 \(\rho^{20}\)，依次代入前一步解后首式为
\[
 \begin{array}{c|l|l}
 &\text{首式}&\text{解}\\ \hline
 7&8e_0(e_0D-k)& k=e_0D\\
 4&-e_0(5e_0-3J)D&e_0=3J/5\\
 3&e_0\{d_1/4-(3e_0+2J)D\}& d_1=76JD/5 .
 \end{array}                                                         \tag{3}
\]
第 3 号行在 d 未代入前的十四阶为 \(e_0 d/4\)，十五至十九阶为零。
在 \(JD\ne0\) 下每一步的对角主元非零。
有 \(K_{\rm raw}\sim (5D/(3J))\rho^{-3}\)，取使它为正的一支。
沿该支 d 的首项为 \((76/5)JD\rho^6\)。

**二次主导。** 置
\[
 \begin{gathered}
 a=1,\quad q=\rho^5 Q,\quad \epsilon=\rho^2e_0,\quad
 \delta=\rho^{10}k,\quad d=\rho^4 d_1,\\
 G=-\epsilon(1-\epsilon)\rho^4(4S_{12}-X_0^2)/8+\rho^{10}g_0.
 \end{gathered}
\]
这时 \(r_j=\rho^{28-j}e_0^3 R_j/k\)。
在 \((U,W,r)=(-2,0,0)\) 先用 \(E_0,E_1,E_2\) 解三量。
有
\(W/\rho^5\to e_0s/4+Q/2,\ r/\rho^5\to J-Q\)，
故补上 r 方程 \(r=\rho^{13}e_0^3\tau/k\) 除以 \(\rho^5\) 得 \(Q=J\)。
按下表除去 \(\rho\) 的幂。仍逐步代入前解，
写 \(g_* =-(4S_{10}-s^2)e_0^2/8\)，得到
\[
 \begin{array}{c|c|l|l}
 &\text{幂}&\text{首式}&\text{解}\\ \hline
 6&15&-2e_0s(g_0-g_*)&g_0=g_*\\
 \mathcal P&13&-16e_0 C-4s k&k=-4e_0 C/s\\
 4&15&k(12J+5e_0 s)/4&e_0=-12J/(5s)\\
 3&15&e_0d_1/4-4e_0^2 C-2Jk-e_0s k/4& d_1=-304JC/(5s).
 \end{array}                                                         \tag{4}
\]
第 3 号行原本的十一、十三阶为 \(e_0d/4,-2e_0^2d/4\)。
在 \(JsC\ne0\) 下各主元非零。用 \(t=\rho^2\)，有
\(K_{\rm raw}\sim 5C/(3Jt)\)，沿使它为正的一支
\(d\sim-304JCt^2/(5s)\)。

**实下降与守卫。** 在二次主导图中所有除过的方程可以用实数 t 展开，
不用假定 t 为正。事实上 \(\rho\) 变号时，物理量按物理权变号，
\(W,r,q,b\) 为奇，\(U,G,p,a\) 为偶，\(\alpha\) 为偶。
第 1 号行为偶，其余所用行及 \(\mathcal P\) 为奇。
由唯一性，隐解有此奇偶性，表中除后方程均为偶，回到原量也均为偶。
所以这些收敛 Laurent 级数只含 t 的整数幂，等式对两种符号的实 t 都成立。
下节的二次主导图同理。

两图中 \(U,W\) 的大项趋于 \(-2\)，另一项除 \(\rho^5\) 趋于 \(-J/10\)，
且 \((T,\Lambda,M)/\rho^5\to(-2J,-4J/5,4J/5)\)。
故两个 P 除 \(\rho^{10}\) 均趋于 \(-36J^2/25\)，满足 (2)。
(3)、(4) 的主元给出收敛实解析支，分别以 \(\rho,t\) 作参数。
d 在指定半支分别为非零首项的六次、二次函数，穿孔后导数不为零。
故每个足够近的指定侧目标都有局部实解析右逆。
两表的侧别都不使用余式标签，计算也没有除以 \(\tau\)。

## 4. 第三条无穷分支

这节需要 \(\tau sCD\ne0\)，用[上游正则点图](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-quadratic-regular.md)。
取 \(a=1,\epsilon=1,\ t=\rho^2,\ x=L-1=-1/2+t\xi\)，并置
\[
 q=\rho^3 Q,\quad \delta=\rho^{14}k,\qquad
 r_j=r\rho^{15-j}R_j/\tau\quad(j<15).
\]
定义 z 使
\[
 (1+2x)(U+1+2x)+4G
 =\rho^6 z+x(2x+1)tX_0/2
   -(x-1/2)t^2(S_{12}-X_0^2/4)
   -(x+1/2)t^2(R_{14}/\tau)Q .                                       \tag{5}
\]
由前三行和 (5) 解 \(U,W,r,G\)，中心为四个零，主元 \(-4x^3\) 在极限非零。
得到
\[
  U/t\to-2\xi-X_0/4,\quad W/\rho^3\to(s-2Q)/4,\quad r/\rho^3\to Q/2.
\]
补上 \(kr/\rho^3=\tau\)。写 \(P=E_5+2E_6\)。
末四行均从九阶开始，先用 \(P,E_3\) 除以 \(\rho^9\) 解 \(z,S_7\)。
第一行对 z 的首主元为 \(s/8\)，与 \(S_7\) 无关，
消 z 后第二行为 \(d/16\)。写 \(S_7=S_7|_{d=0}+t s_1+O(t^2)\)。
在 \(Q=s\) 时 \(s_1=8C-4sF\)。

此时剩下两行在消元后均可除 \(\rho^{13}\)，零阶依次为
\[
 \begin{aligned}
 \frac{2s E_4-(s-3Q/2)P}{\rho^{13}}
    &\longrightarrow C(3Q-2s)(\xi+X_0/8)+sD(5Q-2s)/8,\\
 \frac{s E_5-(2Q-s)P}{\rho^{13}}
    &\longrightarrow -4C(Q-s)(\xi+X_0/8).
 \end{aligned}                                                       \tag{6}
\]
此两组合的九阶在消元前就消失，所以用 z 和 \(S_7\) 的一阶修正即可核对。
取简单解
\[
             Q=s,\qquad \xi+X_0/8=-3sD/(8C),\qquad k=2\tau/s .
\]
在此 \(U/t\to3sD/(4C)\)，
\((W,\Lambda,M)/\rho^3\to(-s/4,s/4,-3s/4)\)，
\((P_L,P_p)/\rho^6\to(-3s^2/16,3s^2/16)\)。
另一个 \(Q=2s/5\) 的候选不在这里使用。
于是按 §3 的实下降有
\[
              K_{\rm raw}\sim(2\tau/s)t^3,\qquad
                         d=16(sF-2C)t+O(t^2).                       \tag{7}
\]
要求 \(K_{\rm raw}>0\) 即得 §1 的侧别。

## 5. 两个有限四次因子图

下面要求 \(\tau\ne0\)，取 \(\rho=L=1,\ \alpha=\ell,\ \epsilon=K/\ell\)。
于是 \(r=\tau/\ell,\ r_j=rR_j/\tau,\ \delta=K\epsilon^2\)。
两图均在 \(\epsilon\to0\) 展开。固定 p、q，记
\[
 r_0=J+pq/4,\quad c_0=-(4S_{12}-X_0^2)/8,\qquad
 G=\epsilon(c_0+g).
\]
用 \(E_0,E_1,E_2\) 解 \(U,W,r\)，主元非零，初值为
\(p/2,q/2,r_0\)。首三行的导数矩阵按此列序是
\(\left(\begin{smallmatrix}q&p&1\\-2&0&0\\0&-2&0\end{smallmatrix}\right)\)。
各剩余行的常数项全零。令
\[
               Y=E_3-E_4-qE_1/2-pE_2/2 .
\]
这里 Y 暂为行名。\(Y,E_4,E_5,E_6\) 对 \(\epsilon\) 的一次项依次为
\[
                       d/4,\quad r_0 g,\quad 0,\quad 0 .             \tag{8}
\]
用 \(y_2,b_2,c_2,d_2\) 记二阶系数在 \(d=0\) 的值。
\(E_4\) 以外三行对 \(U,W,r,G\) 的零阶偏导全零。
第 4 号行仅对 G 的偏导可能非零，且 G 已显式指定。
故只需代入 \(U,W,r\) 的一次修正求二阶项。

当 \(g=K=0\) 时
\[
 \begin{aligned}
 c_2&=-2Cp+2Dq,\\
 d_2-X_0c_2/4&=-2E_*p+2JD+3Dpq/2,\\
 y_2&=4E_*+Cp+3Dq-2r_0F .
 \end{aligned}                                                       \tag{9}
\]
当 \(r_0=0\) 而 \(K=k\) 时，定义
\[
 \mathcal B=2pD_p-2qD_q-5JpX_0/8-sp^3/32-q^3/8                     \tag{10}
\]
其中 \(D_p,D_q\) 为 [H 过零页](H-ZERO.md) 的两个系数。
写 \(r=r_0+\epsilon r_1+\cdots\)。此时
\[
 \begin{aligned}
 r_1 &=4Jg,\qquad c_2=-2Cp+2Dq+g\mathcal B,\\
 d_2-(p+X_0)c_2/4&=(Cp^2-4E_*p-4JD)/2,\\
 b_2+c_2/2-r_1g&=-10Jg^2+3Jk-Cp-Dq,\\
 y_2-c_2/2&=-5Jk+2Jg^2+4E_*+2Cp+2Dq .
 \end{aligned}                                                       \tag{11}
\]
这些是脚本中最后一次精确系数提取。

**有限 \(\ell\)。** 取 \(CD\ne0\) 及简单实根
\[
                   3Cp^2-4E_*p+4JD=0,\qquad q=Cp/D .               \tag{12}
\]
要求
\[
 p q\, r_0\,(4J-3pq)(4J+9pq)\{2(E_*+Cp)-r_0F\}\ne0 .
\]
因 \(r_0\ne0\)，可直接令 \(K=\epsilon\tau/r\)，等价于添
\(K r=\epsilon\tau\) 以 K 为主元。由 \(E_4/\epsilon=0\) 在零阶得 \(g=0\)，
再由 \(E_5,E_6\) 除 \(\epsilon^2\) 得 (9) 的前两式，恰解出 (12)。
最后用 \(Y/\epsilon=0\) 解 d，得到
\[
 d=-4\epsilon\{4E_*+4Cp-2r_0F\}+O(\epsilon^2),\qquad
 K\sim\epsilon\tau/r_0 .
\]
(2) 中 M 及两个 P 在中心分别为
\((4J-3pq)/8,\ (4J+pq)(4J+9pq)/64,\ 3(4J+pq)^2/64\)。
故该根给 §1 的真逆。

**有限正 K，无穷 \(\ell\)。** 取 \(JC\ne0\) 及简单实根
\[
   Cp^2-4E_*p-4JD=0,\qquad q=-4J/p,\qquad
   g=(4Cp-8E_*)/\mathcal B,\quad p\mathcal B\ne0 .                  \tag{13}
\]
再取简单正根
\[
     3Jk^2-(10Jg^2+4E_*)k+g\tau=0,\qquad
                   12E_*-5Jk+2Jg^2\ne0 .                           \tag{14}
\]
若 \(Jg\tau<0\)，二次式自动有一个简单正根，仍需后一个非消失条件。
固定 p 后先令 \(q=4(\epsilon r_*-J)/p\)，即 \(r_0=\epsilon r_*\)。
补上 \(k r/\epsilon=\tau\)，其零阶为 \(r_*=\tau/k-r_1\)。
\(E_4,E_5,E_6\) 均除以 \(\epsilon^2\)。
先用 (11) 的前两行解 p、g，恰为 (13)。
再用 \(E_4\) 的 \(b_2+r_* g=0\)，按 (11) 化成 (14)。
由 \(Y/\epsilon\) 解出
\[
                      d=-4\epsilon(12E_*-5Jk+2Jg^2)+O(\epsilon^2).
\]
因此 \(\epsilon\) 可取两号，且 \(K\to k>0,\ M\to2J\)，\(UW\ne0\)。
可按 H 过零页回读到 J14 的 27 维多项式图，在两侧邻域上都给局部实解析右逆。
这里两个 P 在中心同时为零，可用下面的恒等式核对穿孔域上的非消失。
令 \(Z=TK/4+\operatorname{res}(S/e)-\operatorname{res}(eR/S)/K\)，
其中 e 是本图的第五门四次因子，R 是原余式。第 0 号行给
\(2UW=T-\epsilon(B+\tau/K)+\epsilon^2 Z\)，故有
\[
 \begin{aligned}
 M+\Lambda&=r_0+2(U-p/2)(W-q/2)-\epsilon^2 Z,\\
 P_p&=(M+\Lambda)^2+\epsilon^2\{TZ-(B+\tau/K)^2/4\},\\
 P_L&=P_p-M(M+\Lambda).
 \end{aligned}                                                       \tag{15}
\]
写 \(r_c=\tau/k-4Jg\)。因 \(M+\Lambda=\epsilon r_c+O(\epsilon^2)\)，
有 \(P_L/\epsilon\to-2Jr_c\)。因此附加
\[
         r_c\ne0,\qquad r_c^2+TZ-(B+\tau/k)^2/4\ne0                 \tag{16}
\]
就保证两侧每个充分近且 \(d\ne0\) 的目标都有正则真逆。
第二式用墙点数据 \(p,q,K=k,T=-2J\) 求值，正是 \(P_p/\epsilon^2\)
的极限。固定其它量时该式对 \(R_{11}\) 的斜率为 \(2J/k\ne0\)。
即便不加 (16)，多项式图与目标同维，右逆在每点满秩，局部把开集送到开集。
故两个非恒零守卫的乘积不能在任何开子集上处处为零。
取稠密真逆及闭包，给 §1 最后一行的结论。

在本目录运行 `python -B quarter_lifts.py`，依赖
[固定上游](radial_six.py)、Python 3.12、SymPy、python-flint。
这是经典证明及精确运算，未做 Lean。
