# 同支全常数族的小 K 端与零指标开室

沿用 [FULL-LINE](FULL-LINE.md) 的 \(\Xi,c,s\) 和中心。
记 \(x=S_{14},y=S_{13},z=S_{11},\ m=3xy-4z,\ \tau=R_{15}\)，
\(A_9=-2[v^9]\sqrt{v^{16}S(1/v)}\)。
令 \(a_s=\operatorname{sgn}(A_9\tau)\)，用
[旧指标低项公式](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-index-lines.md)
记 \(I_*=I_A-Z_9\)，它只读 \(\Xi\)。

**结论。** 对一般固定的 \(\Xi\) 及一般固定的 \(p\ne0\)，
取 FULL-LINE §3 中的任意充分小正 K 及 §2 解出的中心 \(c(K)\)。则
\[
 \begin{gathered}
 d_0=-m/3,\qquad \lambda=\tau/d_0,\qquad C_0=-2A_9\tau^3/d_0^4,\\
 K^2c(K)=C_0\left(1,\frac x2,\frac y2,\frac{2z-xy}4\right)+O(K).
                                                               \tag{1}
 \end{gathered}
\]
在每个这样的中心附近，可取 FULL-LINE §1 的同支开侧，
使该开集的一般目标满足
\[
                         I_A=I_*+(3a_s+1)/2 .                       \tag{2}
\]
特别地，FULL-LINE §4 的高标签有一个邻域，其中 \(a_s=-1,\ I_*=1\)。
因而在此邻域内固定任意一般的 \(\Xi\)，对于**任意指定** \(\epsilon>0\)，
有非空的 c 开集使同一条正则实解析真门支取遍所有 s，全程
\(0<K<\epsilon\)，同时一般目标的 \(I_A=0\)。
这里改变 c 开集，\(\Xi\) 保持不动。K 在 (1) 中是双零中心的参数，
在真支上则随 s 严格单调。

[五维外区](../FIVE-EXTERIOR-15/README.md) 已给任意足够远的五元组
\((s,c)\) 属于全空间 A 实像闭包，尤其包括 (1) 的远端。
这里在特定开集上给同一支的真逆、正则性、K 和指标的同时控制。
(1) 的四维方向代入该文 §2 的 Q 取 \(m/4\ne0\)。
没有声称此方向的整个锥内都有同支右逆，也未处理任意预定 c 或全部零指标区。

## 1. 用三个低项写中心条件

在 [小 K 页](SMALL-CONSTANT.md) 的高四式上加 \(k=0\)，
采用 FULL-LINE §3 的实解析解，以 \(p=x-4a,K\) 作参数。
置
\[
 \beta=y-4b,\quad d=p\beta,\quad t=1/L,\quad \ell=KL,\quad
 h_*=\tau/(KLd),\qquad A=x-3a,\quad B=y-3b .
\]
当 \(K=0\)，有 \(d=d_0,\ \ell=\lambda,\ h_*=1\)。
下文只在这个近域取极限。下标 0 表示 \(K=0\) 处取值。
用 6、5、3 的次序写三向量，定义
\[
 \begin{aligned}
 W&=(W_6,W_5,W_3),& V&=K(u,w,h+B_{15}),&
 \xi&=-K(F^0_6,F^0_5,F^0_3),\\
 W_*&=(x/2,y/2,(2z-xy)/4),&
 N(Z)&=Z_3-BZ_6-AZ_5 .
 \end{aligned}
\]
h 仍是 [DIVISION](DIVISION.md) 的多项式系数。
上标 0 表示把四个低项 \(R_8,R_6,R_5,R_3\) 置零。
由 \(k=0\) 有 \(N(V)=0\)，直接求导得 \(N(W_p)=N(W_K)=0\)。
低三式等价于
\[
                 (R_6,R_5,R_3)=\xi+R_8 W+rV.
\]
因此在 \(r=0\) 时 \(J_k=0\) 等价于
\[
                \det(\xi_p+R_8W_p,\ \xi_K+R_8W_K,\ V)=0 .           \tag{3}
\]
确实高五式的主元非零，余下以 \(p,K,r\) 做三列，保持各实际标签固定。
此处只需行列式的零点，K 与 \(\log K\) 的列变换不影响零点。

以下 G、J 也置四低项为零。精确分解为
\[
 \xi=K^{-2}c_* V+K^{-1}P,\qquad
 c_*=\frac{K^2\xi_6}{V_6},\qquad
 P=(0,K^2G/u,-K^2J/u).
\]
在已解的高五式上，[小 K 页 §1](SMALL-CONSTANT.md) 给出
\[
 t^4(-2w F^0_6)\to-A_9,\qquad t^3 G\to\mathcal G/(2d_0),\qquad
 t^3 J\to\mathcal J/d_0^2.
\]
这是该页的 \(Y_*/t,G_*/t^2,H_*/t^2\)，取 \(h_*=1\)。
所以 \(c_*,P\) 可解析延拓到 \(K=0\)，并有
\[
 \begin{aligned}
 (c_*)_0&=-2A_9\lambda^2/d_0,&
 (P_5)_0&=-\lambda^2\mathcal G/(p d_0),&
 (P_3)_0&=2\lambda^2\mathcal J/(p d_0^2).
 \end{aligned}                                                       \tag{4}
\]
记 \(b_*=c_*\ell\)，定义解析三向量
\[
 H=c_*\frac{V+\ell(W-W_*)}{K}+P,\qquad
 K^2\xi=-b_*(W-W_*)+KH .                                            \tag{5}
\]
解析性由 \(V_0=-\lambda(W_0-W_*)\) 得到。这里 \(W_0\) 是整个 W 三向量的极限。
特别 \( (b_*)_0=C_0 \) 与 p 无关。

令 \(C=K^2R_8\)。在 (3) 中将两导数列乘 \(K^2\)，模 V 后可用
\[
        -(b_*)_p(W-W_*)+(C-b_*)W_p+K H_p,\qquad
        c_* V_K-P+KP_K+C W_K .                                      \tag{6}
\]
在 \(K=0,C=C_0\) 第二列模 \(V_0\) 等于 \(U=H_0-2P_0\)，
由 (5) 取极限即得。且 \(N_0(U)\ne0\) 一般成立。具体地，
\[
 \partial_{S_3}(P_0)=\partial_{S_3}(H_0)=(0,0,\lambda^2),\qquad
                   \partial_{S_3} N_0(U)=-\lambda^2.                 \tag{7}
\]
在 (4) 中 \(\partial_{S_3}\mathcal G=0,\
\partial_{S_3}\mathcal J=(d_0-m)^2p/32\)，
而高五式到 t 一阶都不读 \(S_3\)。
\(V_0,(W_p)_0\) 张成 \(\ker N_0\)，
故在 \(K=0\) 仿射行列式有简单根 \(C_0\)，于是 \(C=C_0+O(K)\) 解析。
代回即得 (1)。

## 2. 小根处必须再取两阶

令 \(D=(C-b_*)/K\)，并置
\[
 \Delta_i=K(R_i-(W_*)_i R_8)=D(W-W_*)_i+H_i,\qquad i=6,5,3.
\]
在 (6) 第一列除 K 后，模 V 恰为
\[
          D W_p+H_p-\frac{(b_*)_p}{b_*}(H-P).                       \tag{8}
\]
记 \(\beta_0=d_0/p\)，\(M(Z)=Z_5-(\beta_0/p)Z_6\)。
有以下恒等式，其中 \(s_i^\flat=[v^i]\sqrt{v^{16}S(1/v)}\)，
\(b_i^\flat=R_i/\tau\)。
\[
 \begin{aligned}
 N_0(\partial_p H_0)&=0,&
 D_0&=\frac p{\beta_0} M(\partial_p H_0),\\
 (\Delta_6)_0/\lambda^2&=2s_{10}^\flat+A_9 b_{14}^\flat,&
 (\Delta_5)_0/\lambda^2&=2s_{11}^\flat+A_9(b_{13}^\flat-x).            \tag{9}
 \end{aligned}
\]
第二式由第一式、(8) 与 \(N_0(U)\ne0\) 得出，
因为 \(M((W_p)_0)=-\beta_0/p\)，(8) 的极限必平行 \(V_0\)。

为使其余恒等式易于复算，给出 \(H_0\) 的取法。
用小 K 页 §1 的 \(u_0,v_0\)，将其向量 v 的第四项记作 \(r_0\)，
令 \(k_1=[(tk)_1]\)，即保持该页的坐标独立时先取 t 一次系数再代中心。
在 \(h_*=1,d=d_0\) 求值。高四行给
\[
 T/d=1/2+h_*+t r_0/d_0+O(t^2),\qquad
 tk=d(1-h_*)/2+t(k_1-u_0-v_0-r_0)+O(t^2).
\]
由 \(4T=3d-m,\ k=0\) 得
\[
 d=d_0+t d_1+O(t^2),\qquad d_1=-8(k_1-u_0-v_0-r_0/2)/3 .
\]
再用
\((W-W_*)_3=(Bp+A\beta)/2-(m+3d)/8\)，(5) 给
\[
 H_0=P_0+(c_*)_0\left(
  \frac{pu_0}{d_0},\
  \frac{\beta_0 v_0}{d_0},\
  \frac{B_0pu_0+A_0\beta_0 v_0}{d_0}-3d_1/8\right).                  \tag{10}
\]
[核验器](full_line_end.py) 以 \(d_0^2p/\lambda^2\) 乘 (4)、(10)，
代入小 K 页的多项式，直接验证 (7)、(9)。求 p 导数时保持 \(d_0\) 固定。


### 用 \(S_1\) 确认下一阶非零

点号表示固定 \(p,K\) 及其它高标签，沿中心解对 \(S_1\) 求导。
先在原高五式中看参数，只有 \(D_1\) 行含 \(-S_1\)，正规化后是
\(-t^3S_1\)。由非零主元，正规化高五式解的各分量、
\(d,\ell\) 的点导数均为 \(O(K^3)\)，故 \(\dot t=O(K^4)\)。
由 \(t^4F^0_6\) 解析且不直接读 \(S_1\)，有
\(\dot c_*=O(K^2)\)。从 (5) 知 \(\dot H-\dot P=O(K^2)\)。

具体计算 \(\dot P\) 时，在变化后的解上代入原来未改标签的方程，
则旧 \(D_1\) 的点导数为 1，其余高行仍为零。
旧的
\[
 t^7\{2(g+K/4)G-g(g-3L^2-K/4)(\beta D_2-pD_1)\}
\]
有 t 因子，故点导数为 \(O(t^4)\)。旧的
\[
 t^5J-p t^2 E/2+(x+p)t^3(pD_1-\beta D_2)/4-h_*d t^3D_2,
 \qquad E=S^\circ_3-S_3,
\]
在零次项有零值及零梯度，见小 K 页 §1，故点导数也是 \(O(t^4)\)。
由 \(t^2g\to1\) 及 \(t^3G,t^3J\) 有界，依次得
\[
 t^2\dot G\to p,\qquad t^2\dot J\to-(x+p)p/4,\qquad
 \dot H=K V_1+O(K^2),\qquad V_1=(0,-2\lambda,-\lambda(x+p)/2).
\]
因此 \(\dot C_0=0,\ \dot D_0=0\)，且 \(\dot C=O(K^2)\)。
对 (8)、(6) 第二列及 V 的行列式求点导数，取 K 一次项。
(8) 的极限平行 \(V_0\)，所以第二列的点导数不贡献。
又 \(\dot V=O(K^3)\)，得到
\[
 \det\big([K]\dot D\, (W_p)_0+\partial_p V_1,\ U,\ V_0\big)=0,
 \qquad [K]\dot D=\frac{\lambda p M(U)}{2\beta_0N_0(U)} .
\]
这里 \([K]\) 表示在零处取一次系数。因此
\[
 [K]\dot\Delta_5=-2\lambda+\frac{\lambda p M(U)}{4N_0(U)}\ne0          \tag{11}
\]
一般成立。事实上 \(M(U)\) 不读 \(S_3\)，清分母后用 (7) 即可。
以上各次系数都是有理函数，故这里的排除只删去真代数集。

## 3. 九次切口的两个尺度

沿用[旧指标页 §2](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-index-zero.md)
的平方根递推。这里用 \(\omega\) 区别于位移 w，定义
\[
 h_i(\omega)=[v^i]\sqrt{v^{16}S(1/v)-(\omega/\tau)v^{16}R(1/v)},
 \quad f=h_9,\quad
 D_9=3(4h_{11}-2\omega h_{10})^2-50\omega^2h_{10}^2 .
\]
\(Z_9\) 在 \(f=0,\ \omega/\tau>0\) 上求 \(\operatorname{sgn}(f'D_9)\) 之和。
令 \(b=\omega/\tau>0\)，则
\[
 f(\tau b)/\tau=F(b)-R_8 b^2/4,\quad F(0)=-A_9/(2\tau).
\]
F 不读四个低项，九次首项系数为负。
\(F(b)/b^2\) 在零处与无穷处附近各自严格单调，在其余紧段有界。
由 \(\operatorname{sgn}C_0=-a_s\)，当 K 充分小时恰有一个正小根，
另有一个正大根当且仅当 \(a_s=1\)，均为简单根。

**小根。** 有 \(b=K/\lambda^2+O(K^2)\)，且 \(\operatorname{sgn}f'=a_s\)。
把四低项置零后用上标 0 表示，另令 \(I_i\) 为相应根号的倒数在 \(v^i\)
的系数。直接展开得
\[
 \begin{aligned}
 I_1&=\omega/2,\qquad
 I_2=-x/2+\omega b_{14}^\flat/2+O(\omega^2),\\
 I_3&=-y/2+\omega(b_{13}^\flat/2-3x/4)+O(\omega^2),\\
 h_{10}&=h_{10}^0-b(R_6+R_8 I_2)/2,\qquad
 h_{11}=h_{11}^0-b(R_5+R_6 I_1+R_8 I_3)/2.
 \end{aligned}
\]
先由 (1) 消去 \(K^{-1}\) 项。再用 \(b\omega R_8/2\to-A_9\)，
两常数项依次为
\[
 s_{10}^\flat-\frac{(\Delta_6)_0}{2\lambda^2}
            +A_9 b_{14}^\flat/2,\qquad
 s_{11}^\flat-\frac{(\Delta_5)_0}{2\lambda^2}
            +A_9(b_{13}^\flat-x)/2 .
\]
它们由 (9) 同时消失，故 \(h_{10},h_{11}=O(K)\)。
小根 \(b/K\) 是 \(K,C\) 的解析函数，方程不直接读 \(S_1\)，
所以 \(\dot b=O(K^3)\)。将括号先写成
\(\Delta_5/K+R_6 I_1+R_8(I_3+y/2)\) 后求导，即得
\[
                   [K]\dot h_{11}=-[K]\dot\Delta_5/(2\lambda^2)\ne0.
\]
由 (11)，一般有 \([K]h_{11}\ne0\)。这也是有理开条件，
因为小根除以 K 后的首项恰为 \(1/\lambda^2\)。
故 \(D_9/K^2\to48([K]h_{11})^2>0\)，小根贡献 \(a_s\)。

**大根。** 只在 \(a_s=1\) 出现，此时 \(f'<0\)。
记 \(c_i=[v^i]\sqrt{1-v}\)。有 \(R_8/(4\tau)\sim c_9\omega^7\)，
\(R_6,R_5=O(|\omega|^7)\)。在上面的递推中只有 \(R_8\) 能进入最高次，
由 \((1-v)^{-1/2}\) 的二、三次系数得
\[
 \frac{h_{10}}{\omega^{10}}\to c_{10}-3c_9/4=-143/131072,\qquad
 \frac{h_{11}}{\omega^{11}}\to c_{11}-5c_9/8=-39/32768 .
\]
于是 \(D_9/\omega^{22}\to-339859/8589934592<0\)，大根贡献 \(+1\)。
合计 \(Z_9=a_s+\mathbf 1_{a_s=1}=(3a_s+1)/2\)。
各个被计入的根简单且严格判号，零与无穷处均无过界，故在中心的一个邻域内
切口和不变。取此邻域和 FULL-LINE 同支开侧的交，即得 (2)。
一般性的量词先对 \((\Xi,p)\) 去掉上述有理函数的坏集，
再对一般 \(\Xi\) 选一般 p，和 FULL-LINE §3 的一般条件相交即可。

本目录运行 `python -B full_line_end.py`，依赖同目录小 K 与常数极点脚本、
python-flint 和 SymPy。核验内容包括 (7)、(9) 的多项式消项、
(11) 的行列式、平方根系数与大根判号。渐近推理及开性为经典证明，
未新增 Lean。
