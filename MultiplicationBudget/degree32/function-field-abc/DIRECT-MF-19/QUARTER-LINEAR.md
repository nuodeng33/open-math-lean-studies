# 线性余项的另一侧与两面交叉时的统一幂界

沿 [JOINT-BOUND](JOINT-BOUND.md) 记三图闭包的并为 \(\mathcal U\)。
用 \(x=S_{14},y=S_{13},H=xy-4S_{11}/3\)，在 \(y\ne0\) 处定义
\[
\begin{split}
Q_p={}&-S_1/y+S_4/4\\
 &-\big(192S_{12}y^2x-48S_{12}x^4+16y^4-120y^2x^3
                    +17x^6+256x^2 S_8\big)/16384 .
\end{split}
\]

**定理。** 满足 \(H=0,\ y\ne0,\ Q_p>0\) 的每一点都在
\(\operatorname{int}\mathcal U\) 中。另在任意固定紧集上，所有联合非内点同时满足
\[
 \boxed{ |D_p|\le C |H|^{1/2}|y|^{1/3},\qquad
        |\nu_p|\le C |H|^{1/4}|y|^{1/3} . }                          \tag{1}
\]
其中 \(\nu_p\) 为下节定义的当前导数。即使 \(y\) 和 H 同时趋零，常数也保持统一。
恢复[全标签物理幅度](H-CONFINEMENT.md) L 后，得到绝对常数形式
\[
           |D_p|^6\le C' |H|^3 |y|^2 L^{21},\qquad
           |\nu_p|^{12}\le C' |H|^3 |y|^4 L^{105}.
\]

特别地，若
\[
 e=X^4+aX^2+bX+c,\qquad S=e^4+l e^2+n e+\gamma X^2+\beta X+\eta ,
\]
则 \(H=0,\ y=4b,\ yQ_p=-\beta\)，末个恒等式按乘开分母理解。
故 \(b\beta<0\) 时所有低余式都允许，该点在联合闭包内部。
合用[二次余项页](QUARTER-POSITIVE.md)，该族潜在非内点须同时满足
\(\gamma\le0,\ b\beta\ge0\)。两个符号分别读取独立的 \(S_2,S_1\)，
这里没有排除它们同时严格的区域。

## 1. 两轴共用的留数

沿[三项比例页](H-MIX-FINITE.md) 取
\[
 \mathcal M(p,q,T)=\operatorname{res}
     \frac{S}{X^4+(x-p)X^2/4+(y-q)X/4},\qquad
 S_{11}=T+3(xy-pq)/4 .
\]
保留当前的 \(D_p,D_q,b_*\)，记 \(\mathcal M,\partial_p\mathcal M,
\partial_q\mathcal M\) 在原点的值为 \(m,\nu_p,\nu_q\)。
若把 \(D_q,b_*\) 也置零，保留 \(D_p\)，所得留数和 q 导数
就是[余式尺度页](H-QUARTER-SCALE.md)的 \(m_q,\mu\)。直接展开得
\[
 \mathfrak m=m_q-yx^2D_q/32,\qquad
 m=\mathfrak m+x^2 b_*/16,\qquad \nu_q=\mu+3x^2D_q/32 .              \tag{2}
\]

取联合闭包外的目标列趋于 \(H=0\) 的点。[双轴页](H-ZERO.md)
给 \(H\ne0\)，[二十九次零面](TWENTYNINE.md)也给 \(y\ne0\)。记 \(N=|H|^{1/4},\ \sigma=\operatorname{sgn}H\)，
取子列使符号固定。由[联合界 §§1,4](JOINT-BOUND.md) 和 (2)，
\[
 \begin{gathered}
 D_p\to0,\quad D_q=O(N^2),\quad b_*=O(N^3),\quad
 m=O(N^2),\quad \nu_q=O(N),\\
 \tau=R_{15}=o(N),\qquad R_*=R_{11}-3(xR_{13}+yR_{14})/4\to0 .
 \end{gathered}                                                       \tag{3}
\]
先沿 y 离零的子列证明，再处理两面同时退化。由 \(|H|=O(|y|^{8/9})\)，
紧集内若 (1) 失效必可取 \(H\to0\) 的反例列。

## 2. p 轴七行和两个指数

令 \(\alpha=y\)，取 \(s\ge N,\ s\to0\)，以
\[
 (\xi,\zeta,A,B)=
 \left(\frac{D_p}{\alpha s^2},\frac{b_*}{\alpha s^3},
        \frac{Hm}{\alpha^2s^6},\frac{H\nu_p}{\alpha^2s^5}\right)
\]
有界为前提。记 \(k=\delta^{1/3}>0,\ U=su,\ h=rP-4\theta/3\)，
在 \(uh\ne0\) 处置 \(t=H/(k\alpha U^3h)\)，沿双轴页 (3) 用
\[
 \begin{gathered}
 K=k/t^2,\quad \ell=t^{-3},\quad g=G/t^6,\quad T=tk\alpha U^3\theta,\\
 (p,q,u_{\rm raw},w_{\rm raw})
       =(rU,tk\alpha U^2P,U/t^3,k\alpha U^2W/t^2).
 \end{gathered}
\]
引入
\[
 \begin{aligned}
 D&=\xi/u^2,& E&=\zeta/u^3,& V&=ktm/(\alpha U^3)=A/(hu^6),\\
 v&=kt\nu_p/(\alpha U^2)=B/(hu^5),&
 Z_0&=t^2\tau/(k\alpha U^3),& \lambda&=t/s .
 \end{aligned}
\]
在指定紧图上 \(\lambda=O(1),\ Z_0=O(\tau/s)=o(1)\)，
即使 \(\lambda\to0\) 也可使用以下公式。

先按双轴页 (1) 作 p 轴换行，交换 1、2 号行，再将第 2 号行的
\(K u_{\rm raw}yx/4\) 倍加入第 5 号行，减去其
\(K u_{\rm raw}y(x^2/32-5px/16)\) 倍于第 6 号行。行号从零开始。
按以下两列指数乘 \(t^n\)、除 \(U^j\)，除第 2 号行外再除 \(k\alpha\)，
\[
 n=(5,8,9,8,14,14,14),\qquad j=(3,2,1,3,3,3,4) .
\]
具体用 \(m,\nu_p,\nu_q\) 换掉 \(S_3,S_5,S_6\)，三角主元为 \(1,1/4,1/4\)。
以 \(\omega\) 记单项指数，前七个变量为
\(K,u_{\rm raw},w_{\rm raw},\ell,g,q,p\)，
下标 \(10,12,13,14,16,17,18,34\) 依次是
\(m,\nu_p,\nu_q,b_*,D_p,D_q,T,\tau\)。
把 \(V,v,Z_0,D,E\) 视为有界参数，每项带因子 \(\lambda^i s^{i+j'}\)，其中
\[
 \begin{split}
 i&=n-(2,3,2,3,6,-1,0)\cdot\omega
                 +\omega_{18}-\omega_{10}-\omega_{12}-2\omega_{34},\\
 j'&=\omega_1+2\omega_2+2\omega_5+\omega_6
       +3(\omega_{18}+\omega_{10}+\omega_{14}+\omega_{34})
       +2(\omega_{12}+\omega_{16})-j .
 \end{split}
\]
[脚本](quarter_linear.py) 逐项核验 \(i,i+j'\ge0\)。
只保留 \(i+j'=0\) 的项，按 (3) 将 \(D_q,\nu_q,Z_0\) 置零。
在 \(\lambda\ne0\) 时等价于把 t 置一、U 换成 \(U_c=U/t\)。
因为 \(1/U_c=\lambda/u\)，结果连续延拓到 \(\lambda=0\)。

第 2 号行给 \(G=1-r/2+\delta(4-3r)/8\)，主元为 2。
余下六行从零编号记为 \(F_i\)，同时作
\[
 F_3\gets F_3+F_4-rG F_1,\quad F_4\gets-F_4,\qquad
 F_5\gets F_5+\frac{k(4y^2+x^3)}{32U_c}F_1 .
\]
得到[二次余项页 (2)](QUARTER-POSITIVE.md) 同一个矩阵 L，
六行结果为
\[
 L(\theta,P,W,D,E,V,v,Q,1)^t+
      \left(\frac{R_*}{\alpha U_c^3},0,0,0,0,0\right)^t,\qquad
 Q=\frac{k^2 Q_p}{U_c^2}
    =\left(\frac Ns\right)^8\frac{Q_p}{\alpha^2 h^2u^8}.              \tag{4}
\]
末行换行和常数项由程序从原七行核验。首行附加项趋零。
这些结论在 \(\delta>0,\ uh\ne0\) 的紧图上一致成立，也可按形状求导。

## 3. y 离零时大于 N 的尺度

若 (1) 失效，可沿子列取
\[
 s=\max\{|D_p/\alpha|^{1/2}, |H\nu_p/\alpha^2|^{1/5}\},\qquad
 s/N\to\infty .
\]
由 (3) 有 \(s\to0,\ \zeta,A\to0\)，且 \(\max(|\xi|,|B|)=1\)。
取收敛子列。此时 (4) 中 \(Q\to0\)，留数列 \(V\to0\)。

若 B 的极限非零，[三项比例页 §§1–3](H-MIX-FINITE.md) 对方向
\((\xi,0,B)\) 给简单实根。这里仅用其矩阵和简单根结论，
其中两个旧列坐标换为 \(D-3r^2/64,\ E+rD-r^3/64\)，
且 \(u^5hv=B\ne0\) 保证可消去 v。
若 B 的极限为零，则 \(\xi=\pm1\)，用[双轴页 §§2–4](H-ZERO.md)
对方向 \((\xi,0)\) 的简单实根，那里 \(3rP-4\theta\ne0\)。
两种情形都可由隐函数定理恢复实际七行的实解。
\(K>0,\ u_{\rm raw}\ne0\)，由[实秩一逼近](H-RANK.md) 即得矛盾。
于是 (1) 在联合闭包外成立。用连续性延至非内点，紧集上的一致性由紧性得到。
这里不把 y 趋零的列纳入 (1)。

## 4. y 离零时正号的度

现在取 \(s=N\)，由 (1) 至 (3) 可取子列使 \(\xi,\zeta,A,B\)
及 \(C=Q_p/\alpha^2\) 都有极限。若墙点 \(Q_p>0\)，则 \(C>0\)。
[四次旗页 (4)](QUARTIC-FLAG.md) 取 \(T_{\rm flag}=1/N\) 后，
四个物理输入的极限为
\[
           (p_{\rm flag},m_{\rm flag},w_{\rm flag},u_{\rm flag})
                     =(-4\sigma\alpha\zeta,-4\alpha^2 A,0,0).
\]
这里用到了 \(m-\mathfrak m=O(N^3)\)。
与[二次余项页 §1](QUARTER-POSITIVE.md) 完全相同，
[四次旗覆盖](QUARTIC-COVER.md) 迫使 \(-2A\ge\zeta^2\)。

由 (4)，现在 \(Q=C/(h^2u^8)\)。[二次余项页 §§3–4](QUARTER-POSITIVE.md)
给相同六行与五约束的非零度，紧零集上 \(u\ne0,\ h<0,\ \delta>0\)。
其同伦仅用 \(C>0,\ -2A\ge\zeta^2\)，不要求 \(\xi,B\) 的符号。
程序复用该页的矩阵和全部度检验。恢复第 2 号行与 t 时主元非零，
实际七行在所取紧域上仍有实解。再次用 \(K>0,\ u_{\rm raw}\ne0\)
和实秩一逼近，排除所假设的联合闭包外序列，定理得证。

## 5. 两面同时退化

现在令 \(y\to0\)，记
\[
          b_0=|y|^{1/9},\quad \rho=N/b_0^2,\quad \epsilon=\operatorname{sgn}y.
\]
仍取子列保持符号固定。[联合界 §3](JOINT-BOUND.md) 给
\[
 \rho=O(1),\quad D_p=O(b_0^7),\quad \nu_p=O(b_0^5),\quad S_1=O(b_0^3).
\]
确实 \(D_p=S_9/2+O(y)\)，而 \(\nu_p\) 是
\(\operatorname{res}(X^2 S/(X^4+xX^2/4+yX/4)^2)/4\)，其中 \(S_{11}\)
取 \(3xy/4\)。它等于 \(S_5/4+O(|y|+|S_9|+|S_7|)\)。
此外 \(R_{13}=O(|\tau|^{3/5})=O(|H|^{3/17})=O(b_0^{24/17})\)。

若 (1) 不成立，可取趋于零的 \(\rho\)，使
\[
 n=\max\left\{ |D_p/b_0^7|^{1/2},
                 |\rho^4\nu_p/b_0^5|^{1/5} \right\}=O(1),
                      \qquad n/\rho\longrightarrow\infty .            \tag{5}
\]
确实 \(n/\rho\) 是 (1) 两个比值各取相应根后的最大值。
在 §2 中改取 \(s=n/b_0\)，令 \(\omega=(\rho/n)^4\)。
尽管 s 可以无界，仍有
\[
 U=nu/b_0,\quad t=\frac{\sigma b_0^2 n\omega}{\epsilon k u^3 h},\quad
 (\xi,\zeta,A,B)=
 \left(\frac{D_p}{\epsilon b_0^7 n^2},\frac{b_*}{\epsilon b_0^6 n^3},
        \frac{\sigma\rho^4m}{b_0^4 n^6},\frac{\sigma\rho^4\nu_p}{b_0^5 n^5}\right).
\]
由 (3) 和 (5)，\(\max(|\xi|,|B|)=1,\ \zeta,A\to0\)，且
\(Z_0=O((\rho/n)^9|\tau|/N)\to0\)。
下面直接验证这次 p 轴的首式，避免在 \(y=0\) 处沿用固定 y 的极限。

对 §2 以 \(\omega_j\) 表示的单项指数，令
\[
 \begin{aligned}
 c_*&=\sum_{j\in\{2,5,10,12,14,16,18,20,34\}}\omega_j
                -\mathbf1_{\{\text{原行号}\ne2\}},\\
 e_*&=2i-j'+9c_*+3\omega_8+\omega_{32}.
 \end{aligned}
\]
\(c_*\) 是 \(\alpha=y\) 的幂次，包含显式 y 和所除行因子。
把 \(S_1/b_0^3,R_{13}/b_0\) 看作有界标签后，所得标量因子为
\[
                        n^{i+j'}\omega^i b_0^{e_*}.
\]
脚本核验全部 \(e_*\ge0\)，且 \(i=0\) 时 \(j'=e_*=0\)。
故 (5) 下恰可只看 \(i=0\)，除去 (3) 中趋零的标签。
这就是 §3 的同一首式，与 \(s\) 的大小无关。
求导时其余因子在所用紧域上也保持有界。沿子列使 \(\xi,B\) 收敛，
再次使用 §3 两种简单实根得到矛盾。这证明 (1) 对闭包外点一致成立，
再用连续性延至全部联合非内点。

**随 y 缩放的符号限制。** 若非内点列有 \(y\to0,\ y\ne0,\ \rho\to0\)，则
\[
               \limsup |y|^{2/3}Q_p\le0,\qquad
               \liminf \epsilon S_1/|y|^{1/3}\ge0 .                  \tag{6}
\]
两式等价，由 \(Q_p\) 的显式多项式可知。
只需在闭包外证明，因每个固定 \(y\ne0\) 处所用比值连续。
取 \(n=\rho,\ \omega=1\)。由 (1) 与 (3) 四个输入均有界。
脚本再核验 \(e_*=i+j'=0,\ i>0\) 时，每项或读 \(R_{11}\) 且 \(i=3\)，
或读 \(S_1\) 且 \(i=2\)。前者趋零，后者正是 (4) 的 Q 列中来自
\(-S_1/y\) 的部分。这也可将 (4) 中的全部 \(i+j'=0\) 项一起代入，
因为 \(D_q,\nu_q,Z_0\to0\) 且没有负的 \(b_0\) 次数。
故极限矩阵仍为 L，\(C=\lim b_0^6Q_p\)。
四次旗的输入现在为 \((-4\sigma\epsilon\zeta,-4A,0,0)\)，
结合 §4，若 C 正就得到同样的矛盾，证明 (6)。

## 6. 联合体积

固定紧集内取 \(0<|H|\le h_0,\ 0<|y|\le b_1\)。
联合非内点的体积为
\[
             O\!\left(b_1^2\min(h_0,b_1^{8/9})^{315/68}\right).
\]
实际取 \(y,H,D_p,D_q,b_*,m,\nu_p,\nu_q,S_1\) 及其余自由坐标，
这些三角替换的主元均为非零常数。固定 y、H 后，(1) 两项与 \(S_1\)
给出的 y 指数和是 1。七个待积高部坐标按上述次序从 \(D_p\) 起，
H 指数依次为 \(1/2,1/2,3/4,1/2,1/4,1/4,0\)。
按[联合界 §4](JOINT-BOUND.md)，五个余式再给 \(15/17\)。
积 H 的上限是 \(O(\min(h_0,|y|^{8/9}))\)，指数总和加一为 \(315/68\)。
因而单独限制 H 时也有 \(O(h_0^{315/68})\) 的估计。

在本目录运行 `python -B quarter_linear.py`。这是经典实分析证明配合精确多项式核验。
