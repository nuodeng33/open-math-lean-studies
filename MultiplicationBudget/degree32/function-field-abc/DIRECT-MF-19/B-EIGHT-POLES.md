# 八行判定所用七行曲线的全部有限参数极点

沿 [八行页](B-EIGHT.md) 的 \(p,q,h,m,\sigma,\theta,\mathcal H\)，
固定一般两旗和 Y。令 \(\theta_1\) 为 \(\sigma=0\) 的值。
假定 \(hpql(B-l)(2h-pq)(h-2pq)\ne0\)，另要求下文的 \(R\ne0\)。
这里 R 是一个标量。一般性总可同时满足，下文明确各处所需的标签主元。

**结论。** 在有界 \(\theta\) 处，只有 \(\sigma=0\) 可能出现无穷支。
一般资料上有 22 个 t 的一阶极点和两个二阶极点，\(\sigma\) 都是局部参数。
\(\mathcal H\) 在前一组各有一个简单零点，在后一组有相同的非零极限。
因此 \(\sigma=0\) 的有限七行纤维剩 \(2657-22-2=2633\) 个点计重。
这里计算曲线上固定 \(\sigma\) 的交数，t 的极阶不应再作乘数。
对有界 \(\theta\) 的结论使用八行页 §2，未使用该页的八行计数结论。

## 1　穷尽与中心坐标

按 [B-SEVEN](B-SEVEN.md) 的势，写
\[
 z=(u,x,y)=(u,v-(A-k)u,d-(B-l)u),\quad
 \Phi=-\sigma t^2/2 +t g+\varphi,\qquad
 g=w S(z;\sigma)+2se+a(z;\sigma)s+b(z;\sigma)e+c(z;\sigma).
\]
这里 \(g=\operatorname{res}(Y/P)|_{t=0}\)，\(\varphi\) 不读 t。
令 \(J=[w^3]\varphi,\ \varphi_3\) 是关于 \(w,s,e\) 的三次部。
[b_g2.py](b_g2.py) 用倒序系数核验
\[
 \partial_v\varphi_3=w^2(qw-3e),\quad
 \partial_d\varphi_3=w^2(pw-3s),\quad
 \varphi_3|_{w=0}=e^3/3-kes^2-ls^3/3.
\]
不含 t 的次数不超过三。取 \(\sigma=0\)，令 \(z_0\) 为 S 的唯一驻点，
\(Z=z-z_0,\ R=S(z_0;0)\)。有
\[
 S=R+\tfrac12 Z^\top D Z,\quad
 D=\begin{pmatrix}6h&0&0\\0&0&-6\\0&-6&0\end{pmatrix},\quad
 J=c_1^\top Z,\quad c_1=(h,q,p)^\top,\quad
 \gamma=c_1^\top D^{-1}c_1=(h-2pq)/6.
\]
J 的常数也由 \(6J=S_u-pS_x-qS_y\) 精确给定。

现取有界的 \(\sigma,u,v,d\)（[八行页 §3](B-EIGHT.md) 保证三坐标的界）。
若 \((w,s,e,t)\) 无界，按其最大绝对值归一后取极限。
v、d 行的三次部与 t 行的二次部给
\(w^2(qw-3e)=w^2(pw-3s)=se=0\)，故 \(w=0\)。
再看 s、e 行，即上述 \(w=0\) 的三次势加 \(2est\) 的偏导。
由 \(l\ne0\)，不论 e 或 s 为零都迫两者全零。
所以 t 严格主导。s、e 行反解给
\[
               |s|+|e|=O(1+|w|^2/|t|).
\]
确实将 s、e 的平方项除以 t 后可以吸收。
若 \(|w|^2\gg |t|\) 且比值趋无穷，则 s、e 都是 \(o(|w|)\)，
v 行以 \(qw^3\) 单独主导，矛盾。因此 \(w=O(\sqrt{|t|})\)，s、e 有界，
由 t 行 \(g-\sigma t=0\) 得 \(\sigma\to0\)。
到此只用 \(pql\ne0\) 及三坐标有界，适用于紧参数族。

## 2　w 有界的 22 条支

六个变量 \(z,w,s,e\) 有界，驻点方程除以 t 后得
\(\nabla g(\cdot;0)=0\)。先以 \(2se\) 的可逆 Hessian 解 s、e，
得约化势 \(w S(z;0)+M(z)\)。令 \(J_0=2xy-hu^2\)。
[b_g22.py](b_g22.py) 逐项核得
\[
 S_2=-3J_0,\qquad
 2M_4=-5u^3[(pq+2h)u+2py+2qx]-6u^2J_0,\qquad
 M_3(0,x,0)=(B-l)x^3,\quad M_3(0,0,y)=-y^3.
\]
下标为齐次次数。\(Y_{19}\) 自由平移 S 的常数，
所以 \(R\ne0\) 给一张光滑二次面，射影闭包也光滑。
w 由法向梯度唯一给出，局部长等于 M 限于 \(S=0\) 的切梯度的交长。

**复计数。** 在复数上将非奇异四元二次型化为二阶行列式，
射影面就是 \(\mathbb P^1\times\mathbb P^1\)。
令无穷远方程为双次数 \((1,1)\) 的 B（本段局部符号），在面上写 \(M=F/B^4\)，F 双次数 \((4,4)\)。
微分的分子 \(B\,dF-4F\,dB\) 为 \(\Omega^1(5,5)\) 的截面，
两分量的双次数为 \((3,5),(5,3)\)。若无公共曲线，交长为
\(3\cdot3+5\cdot5=34\)，直接用两族母线各自自交零、交叉为一。

在 \(B=0\) 上，\(F=-5u^3[(pq+2h)u+2py+2qx]/2\)。
\(u=0\) 处是两个三重根，直线因子不消。其余用 \(u=1,\ 2xy=h\)
得两个单根，判别式 \((pq-2h)^2\ne0\)。
在每个根取局部坐标 \(B,\xi\)，理想为
\((B F_B-4F,BF_\xi)\)。简单根时 \(F_\xi\) 是单位，局部长一。
三重根时 \(F_B\ne0\)：\(M_4\) 的环境梯度在两轴均为零，
法向一次项来自上面非零的轴上三次项。
于是第一式以主元 \(-3F_B\) 解出 \(B=B(\xi)\)，首阶为三。
代入 \(F_\xi\) 首阶为二，第二式的阶为五。
故无穷远四点全孤立；正维射影交集不可能只在仿射补集内。
仿射交长恰为 \(34-2-10=22\)。

\(Y_{15},Y_{17},Y_{18}\) 给 M 的三个梯度可逆线性平移，
不改 S 或已解的 s、e。因此一般时 22 个中心全简单。
\(Y_{11}\) 给 g 的常数平移，故各中心 \(g_0\ne0\)。
令 \(\eta=\sigma t\)，用
\[
       g=\eta,\qquad \sigma\nabla\varphi+\eta\nabla g=0
\]
在 \(\eta=g_0\) 处作隐函数提升，逐中心得到唯一解析支。
\(\partial_w g=-m(L)\) 给
\[
        \mathcal H/\sigma=h\,\partial_w\varphi/\eta+\theta-\theta_0 .
\]
右边极限随 \(Y_7\) 的斜率为 \(h/g_0\ne0\)，一般非零。
这些一阶零点在仿射八行计数中必须扣掉。

**实指标。** 用 [J44V §1–2](../J44V/README.md) 的 \(J'=L+(\theta_1-\theta_0)/h\)，
在 \(\alpha=0\) 时 (5) 的恒等式无须除以 \(\alpha\)，给
\[
   g=P_0(W)+B_0(T,T)-\mu(T)-a'(\mu(L)+Q(W)/3).
\]
这里 \(P=(H_0-W/3)J'+T+Z(W)+a'J'+d'\)，
由 P 的八、六、五次确定 W，再由四次定 \(a'\)，二、一次定二维 T；
g 不读常数 \(d'\)。由此 \(R=Q_*/3\)，条件 \(S=0\) 就是 \(Q(W)=Q_*\)。
T 块 Hessian 行列式为 \(-4\)，以 S 为法坐标时与乘子组成另一双曲对。
两项符号乘积为正。J44V §4 的角度计算仍适用，因为无穷远的四、三次主部
及其非零判据与 \(\alpha\) 无关。所得六阶 Hessian 符号和为
\[
       D_g=\sum\operatorname{sgn}\det\operatorname{Hess} g
          =\begin{cases}-2&R/h>0,\\-4&R/h<0.\end{cases}
\]
原七阶 Hessian 沿支的行列式渐近于
\(-\sigma t^6\det\operatorname{Hess}g\)，混合列为 \(O(\sigma)\)，
Schur 补误差 \(O(\sigma^3)\)。因此 \(\sigma\) 从负到正时，
这些支给七行度的跳量 \(-2D_g\)，给同一度乘 \(\operatorname{sgn}\mathcal H\)
后逐点的跳量全为零。

## 3　w 无界的两个中心

沿子列令 \(\rho=\lim w^2/t\)。将 z 行除以 wt，w 行除以 t，得到
\(DZ+\rho c_1=0,\ S+3\rho J=0\)。
所以 \(J=-\rho\gamma,\ S=R+\rho^2\gamma/2\)，
\(\rho^2=2R/(5\gamma)\ne0,\ S=6R/5\)。由 t 行得到
\[
              W=\lim\sigma w=6R\rho/5,\qquad
              T=\lim\sigma^2t=36R^2\rho/25.
\]
改用 \(w=W/\sigma,\ t=T/\sigma^2\)。
归一化势 \(\sigma^3\Phi\) 的零阶为
\[
                W T S + W^3 J-T^2/2 .
\]
z、W、T 保留梯度，s、e 两行再各除 \(\sigma\)。这两行在零处对 s、e
的矩阵为非对角 \(2T\) 的交换阵倍数，因 \(W^2 s,W^2 e\)
只给一次势。先解 z 块 \(WT D\)，其余约化势为
\(RWT-\gamma W^5/(2T)-T^2/2\)。
两个中心的二阶行列式均为 \(12R^2/5>0\)，所以两支唯一且解析。
实中心当且仅当 \(R\gamma>0\)。

实情况下 WT 与 R 同号，z 块行列式号为 \(-\operatorname{sgn}(hR)\)，
s、e 块为负。两行除 \(\sigma\) 的合因子为正，
原换元对 Hessian 作合同，乘 \(\sigma^3\) 在七维带来 \(\operatorname{sgn}\sigma\)。
因此原度号为 \(\operatorname{sgn}(\sigma h R)\)。
\(\mathcal H\to-6hR/5\) 非零。
这两支对七行度和乘 \(\operatorname{sgn}\mathcal H\) 后符号和的跳量分别为
\(4\operatorname{sgn}(hR)\mathbf1_{R\gamma>0}\) 和 \(-4\mathbf1_{R\gamma>0}\)。

**零处有限根。** 七余式主元在 \(\sigma=0\) 仍独立，故一般时有限点横截，
不会另有竖直曲线分量。由前两节的穷尽和隐函数唯一性，
对充分小非零 \(\sigma\) 恰有 24 个根逃离，余下 2633 个根延至有限部分。
上述两个符号跳量只计算有界参数的极点，仍须单算无穷端。
本页为经典证明及未特化符号运算，复算命令见[八行页](B-EIGHT.md)。
