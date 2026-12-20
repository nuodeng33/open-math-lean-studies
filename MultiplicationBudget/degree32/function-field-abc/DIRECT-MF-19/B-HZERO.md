# 在有序 B 的零旗 h 上排除高阶发散

用 [B-SEVEN](B-SEVEN.md) 的原始变量和 [正规势](B-GROWTH.md) (4)。
固定 \(Y_{16},\ldots,Y_{30}\) 的一般极限，允许目标其余槽在有界集内任意变动。
特别地 \(p=A-2k,\ q=B-2\ell\) 在 \(h\to0\) 时乘积趋非零，
因为 \(24h=15pq+8Y_{27}-7Y_{30}Y_{29}\)。设 A,B 和第三旗 \(\theta\) 有界，
\(h\ne0,\ h\to0\)。所有结论可用于复列。

**定理。** 设七个余式和三个商条件全部满足。用剪切坐标
\[
 X=v-(A-k)u,\quad D=d-(B-\ell)u,\quad R=\max(1,|u|,|X|,|D|),
 \qquad W=\max(|w|,|S|,|E|),
\]
其中 S,E,T 为 [B-GROWTH](B-GROWTH.md) 的三角平移量。则

* \(W=O(R^2)\)。特别是 \(R=O(1)\) 时，整个十二次因子的非常数部分都受控。
* 若 \(R\to\infty\)，则 \(u=o(R),\,w=o(R^2),\ \alpha=\sigma/h=O(R)\)，
  且 X、D 中恰有一项与 R 同阶（按子列）。

这把有界旗极点的非常数部分缩到单轴问题。单独解七个余式时有
[两条高阶逃逸](B-SEVEN-ESCAPE.md)。本证明必须使用原商，
不从任何一般纤维长度推断特殊纤维。

## 1　不含 h 分母的精确式

把 \(\alpha\) 当独立量，\(\sigma=h\alpha\)。
在七行的势中置 \(\Phi=-\sigma T^2/2+T(2SE+G)+\varphi\)，
\(\varphi\) 为 [正规势](B-GROWTH.md) (4) 的后三次项及 \(CS^2+PS+QE+J\)。
下标 z 表示对 \(z=(u,X,D)\) 求偏导，次序固定，参数先不动。

记 \(s_*= (m,3y,3x)\) 为 [中心商向量](B-FIFTEEN.md) 的 s，
\(r_*\) 为该文的 r（按 \(\bar3,5,6\)）。记 \(H_7=G''_7\) 为第一商项，
其中商的定义使用原十二次而非平移后的变量。
则 \(x=X+O(1),y=D+O(1)\)，两个差只读高标签和两旗。有精确恒等式
\[
\begin{split}
 m&=b-3hu-3\sigma/2,\qquad C_z=-s_*, \qquad 2C+H_7=\alpha(\theta-\theta_0),\\
 G_w&=3hu^2-2bu-6xy+g_0,\qquad G_w+H_7=\alpha(m+\sigma),\\
 [w^3]J&=-m/3+qx+py=:j,\qquad
 (r_*)_w=2s_*,\\
 r_*+G_z&=(u-2Ak,A,0)H_7+\alpha L .                                   \tag{1}
\end{split}
\]
这里 \(\theta_0\) 如 [B-EIGHT](B-EIGHT.md)，
\(L=(-3hw,0,0)+O(R^2+|S|+|E|+|\alpha|^2)\)。
\(b,g_0\) 是高标签及 A,B 的多项式，不读 \(\alpha\)；
b 对 \(Y_{23}\) 的斜率为 \(1/2\)，\(g_0\) 对 \(Y_{19}\) 的斜率为 \(-1\)。
可用 \(b=m+3hu+3\sigma/2\) 与第二行定义它们。
此外 \(b=\theta-\theta_0+\sigma/2+O(h)\)，
因为 \(m=\theta-\theta_0-\sigma-3hu+h\,O(1)\)。
这些式子由 [b_hzero.py](b_hzero.py) 直接用长除法、混合偏导和剪切换元核验。
例如第一商项消去后，原七行解上
\[
             r_*=\varphi_z/T+\alpha L \qquad(T\ne0).                  \tag{2}
\]
因此即使 \(\alpha\) 极小，误差也保留它的确切因子。

用 \(r^0=r_*-2ws_*\)。取 \(u,X,D,\alpha\) 权一，S,E 权二，
则 \(r^0\) 至多权三；S,E 的贡献精确为
\(-\alpha(qS+pE,E,S)\)，\(\alpha^3\) 系数为 \((2pq+h,q,p)\)。
记 \(F_3=2\alpha^3+10u\alpha^2+15u^2\alpha+10u^3\)。
权三部分在 \(h=0\) 为
\[
 \begin{pmatrix}
  pqF_3+(qX+pD)(15u^2+15u\alpha+5\alpha^2)+(18u+12\alpha)XD-\alpha(qS+pE)\\
  qF_3/2+(6u^2-\alpha^2)D-\alpha E\\
  pF_3/2+(6u^2-\alpha^2)X-\alpha S
 \end{pmatrix}.                                                        \tag{3}
\]
极限 p、q 不为零是下文多处使用的条件。

**一般性。** 需要 \(h=b=0\) 时 \(g_0\ne0\)，并在 §3 末再排一个真闭条件。
可先给 \(A,B,k,\ell\) 与除 \(Y_{27},Y_{23}\) 外的标签，
以 \(Y_{27}\) 解 h，再以 \(Y_{23}\) 解 b。
这个带旗关联不可约，与高标签空间同维。\(Y_{19}\) 的主元使
\(g_0=0\) 在其上降维，所以一般高部的所有旗都满足所需非零条件。
这一维数论证在只冻结 \(Y_{16..30}\) 时成立。

## 2　假设 \(W/R^2\to\infty\)

先看 \(\max(|S|,|E|)\asymp W\)。另一横向量的偏导给 \(T=O(RW)\)，
因为 \(C=O(R^2)\) 直接由势得到，\(P,Q=O(RW^2)\)。
T 行给 \(SE=o(W^2)\)。若 \(|w|\asymp W\)，X、D 行分别给
\(w^2(qw-3E), w^2(pw-3S)=o(W^3)\)，矛盾。
若 \(w=o(W)\)，除 \(\ell\to0,\ |S|\asymp W\) 外，
[B-GROWTH §2](B-GROWTH.md) 从 (6) 到 (7) 的论证全部适用：
只需用 R 的固定大倍数作 \(1,|\theta|,|u|,|v|,|d|\) 的共同上界，
p、q 的模离零，完全不需要 h 离零。R 有界时由 (6) 第一式直接排除。

考虑 \(\ell\to0,\ |S|\asymp W,\ w,E=o(W)\)。
若 \(R\to\infty,\ \max(|X|,|D|)\asymp R\)，见
[第一横向量过大](B-H-ELL.md) 的独立证明。其余情形先由 E 行及 T 行给
\[
     T=O(W+(R^5+R|w|^2)/W),\qquad E=O(R^2).
\]
当 \(|u|\asymp R\to\infty,\ X,D=o(R)\) 时，必有 \(|w|/R^2\to\infty\)。
否则 w 行的 \(SP_w\) 首项为 \(-5q u^3 S\)，
其余项为 \(O(R^2|T|+R^5)=o(R^3 W)\)。
现在若 R 有界且 w 有界，z 行除 \(S^2\) 直接迫 \(m,x,y\to0\)。
若 \(|w|/R^2\to\infty\)，则同一行给
\[
                   (m,3y,3x)=-(0,0,3w^2/S)+o(|w|^2/W).                \tag{4}
\]
确实 \(P_z=(0,0,-3w^2)+o(|w|^2)\)，
\(Q_z=O(|w|^2), J_z=O(|w|^3)\)，且
\(TG_z=O((W+R|w|^2/W)R|w|)=o(W|w|^2)\)。
R 有界时均得 \(m\to0\)，于是 \(\sigma\to 2b/3\)，
因 \(\ell=h=0\) 时一般 \(b\ne0\)（多一独立条件），
这与有界的 \(G_w=\alpha(m+\sigma)\) 冲突。

若 \(|u|\asymp R\to\infty\)，由 (4) 要有 \(r^0\) 前两项为末项的小量。
但若 \(|\alpha|\gg R\)（比值趋无穷），
第二项渐近 \(q\alpha^3\)，从而 \(|\alpha S|\gg|\alpha|^3\)；
此时首、末项的比趋 q，矛盾。若 \(\alpha=O(R)\) 而 \(|\alpha S|\gg R^3\)，
同样矛盾。最后 \(\alpha S=O(R^3)\) 时 \(\alpha=o(R)\)，
由 (3) 第二项渐近 \(5qu^3\)，末项为 \(O(R^3)\)，仍不可能。
故下面只余 \(|w|\asymp W,\ S,E=o(W)\)。

## 3　w 主导的极点

设 \(|w|/R^2\to\infty,\ S,E=o(|w|)\)。在 X 行中，除 \(T G_X\)
外的项为 \(q w^3+o(|w|^3)\)。因 \(G_X=O(R|w|)\)，可令
\[
             \rho=w^2/T=O(R),\qquad |T|\gtrsim |w|^2/R .
\]
两横向行先给 \(S,E=O(R^2)\)：与 T 相比，S,E 的一次、二次导数项
可吸收，P,Q 为 \(O(R|w|^2)\)。若 \(R\to\infty\)，X、D 行及 u 行
除 \(Tw\) 后先给
\[
           6x=p\rho+o(R),\qquad 6y=q\rho+o(R).
\]
如果 \(\rho\asymp R\)，(1) 给 \(|G_w|\asymp R^2\)，
\(G_w=\alpha(b-\sigma/2)-3\sigma u\) 故 \(|\alpha|\gtrsim R^2\)。
此时 \(r^0/\alpha^3\to(2pq,q,p)\)（右边取极限），
但 \(m=o(R)\)，与平行性冲突。于是 \(\rho=o(R),\ |u|\asymp R,\ X,D=o(R)\)。

### 3.1　有界 R

若 R 有界，由 T 行和 z 行得 \(\sigma=O(1/|w|)\)，
\(6x=p\rho+O(1/|w|),\ 6y=q\rho+O(1/|w|)\)，
\(6hu-2b+h\rho=O(1/|w|)\)。因而极限 \(h=b=0\)，\(g_0\ne0\)，\(m=O(|h|+1/|w|)\)。
w 行除 T 得 \(G_w=-3\rho j+o(1)\)，故 \(\rho\) 不趋零，
否则 \(G_w\to g_0\ne0\) 矛盾。
由 (1) 的 \(G_w=\alpha(m+\sigma)\) 和 \(|G_w|\asymp1\)，
有 \(|\alpha|\gtrsim |w|\)，但 \(r^0/\alpha^3\) 首分量非零而 \(m\to0\)，不可能。

### 3.2　两种速度

现在 \(|u|\asymp R\to\infty\)，令 \(\omega=u^3/w=o(R)\)。
由两横向行可加强为 \(S,E=o(R^2)\)，因为 P、Q 在这里为 \(o(R|w|^2)\)。
七行中的 z,w,T 五行分别给
\[
\begin{aligned}
 6hu-2b-10pq\omega+h\rho&=o(|\omega|),\\
 6x=p(\rho-5\omega)+o(|\omega|),\quad
 6y&=q(\rho-5\omega)+o(|\omega|),\\
 G_w&=-\rho(3j+o(|\omega|)),\\
 \sigma w^2/\rho&=-5pqu^4/2+wG_w+o(R^4).
\end{aligned}                                                          \tag{5}
\]
为给出误差依据，[b_hzero.py](b_hzero.py) 核对 \(G|_{w=0}\) 在 h=0
时的四次部为
\(-5pqu^4/2-5u^3(qX+pD)-6u^2XD\)，其它四次项有因子 h。
在 \(\varphi_z/w^3\) 中由 w 三次给 \((h,q,p)\)，
余项 \(O(R^2/|w|)\)，再乘 \(\rho=o(R)\) 即为 \(o(|\omega|)\)。
在 \(\varphi_w/w^2\) 中 \(J\) 的 w 二次系数为 \(o(R^3)\)，
因其三次部在 \(h=X=D=0\) 消失；
\(P_w,Q_w=O(R^3+R|w|)\) 且 \(S,E=o(R^2)\)，所以余项也是 \(o(|\omega|)\)。
这样 (5) 在 \(\rho,\omega\) 之一极小时仍成立。

记 \(a_0=|\rho|+|\omega|\)。由 (5) 的首行，
\(m=-5pq\omega+h\rho/2-3\sigma/2+o(|\omega|)\)，故
\(j=O(a_0+|\sigma|)\)。
末两行给
\[
 |\sigma|=O\big(|\rho|\,|\omega|^2/R^2+
       |\rho|^2|\omega|\,(a_0+|\sigma|)/R^3\big)=o(|\omega|),
\]
其中 \(a_0=o(R)\)，含 \(|\sigma|\) 的项可吸收。

若 \(\rho=O(|\omega|)\)，则 \(m\sim-5pq\omega\)，
由 \(G_w=\alpha(m+\sigma)=O(|\rho\omega|)\) 得 \(\alpha=O(|\rho|)\)。
(2) 除以 \(\rho w\) 后首式为 \((0,q,p)\)，
因为 \(|\alpha L/(\rho w)|=O(|h|+R^2/|w|)=o(1)\)。
而 \(m\asymp\omega,\ x,y=O(|\omega|)\)，矛盾。

只余 \(|\rho/\omega|\to\infty\)。则
\[
 x\sim p\rho/6,\quad y\sim q\rho/6,\quad
 m=o(|\rho|),\quad j\sim pq\rho/3,\quad G_w\sim-pq\rho^2.
\]
由 \(G_w=\alpha(m+\sigma)\) 和 \(\alpha h\rho=\sigma\rho=o(|\rho|^2)\)，
得到 \(\alpha\sim\rho^2/(5\omega)\)。代回 \(\sigma\) 的界得
\[
     |hu|=O(|\omega|^3/(R|\rho|)+|\rho|\,|\omega|^2/R^2)
              =o(|\omega|^2/|\rho|).
\]
于是 \(b\sim-5pq\omega\)，用 (1) 的 \(G_w\) 两式得到
\[
     10pq\omega u+5pq\rho^2/6+g_0=o(|\omega u|+|\rho|^2).               \tag{6}
\]
又 \(r^0\parallel s_*\) 迫 \(r^0_0=o((R+|\alpha|)^3)\)，
故 (3) 给 \(\alpha/u\) 必趋某个非零根 c，
\[
                         2c^3+10c^2+15c+10=0.                        \tag{7}
\]
若 \(|\rho|\to\infty\)，(6) 迫 \(c=-12/5\)，但 (7) 左侧在该处为 \(494/125\)。
若 \(\rho\to0\)，则 \(\omega u\to0,\ b\to0,\ g_0\to0\)，与一般性矛盾。

### 3.3　末两项的次阶

故 \(|\rho|\asymp1,\ |\omega|\asymp R^{-1}\)，
\(|w|\asymp R^4,\ |T|\asymp R^8,\ |h|=o(R^{-3})\)，且 \(b\to0\)。
两横向行再给 \(S,E=O(1)\)，因为 \(X,D=O(1)\)，
P,Q 的 \(w^2\) 系数有界，其余为 \(O(R^5+R^3|w|)\)。
由 (3)、(7)，\(r^0_1,r^0_2=o(R^3)\)，
而 \(qx-py=o(1/R)\)，故平行性强制
\[
                       p r^0_1-q r^0_2=o(R^2).
\]
在其左侧直接用 h=0 的式子、\(S=E=0,\ x=p\rho/6,\ y=q\rho/6\)
只改变 \(o(R^2)\) 的量。令 \(\alpha=c'u\)，先保留当下 \(c'=\alpha/u\)；
按 (3) 三次部的纯 u 项恒消，不需 \(c'\) 收敛速度。
二次系数不读 \(\rho\)，也不读 \(Y_{23},Y_{19}\) 或第 16 槽及以下。
在 \(A=B=1,\ k=\ell=h=0\) 直接为
\[
                 (Y_{26}-Y_{25}-1)\big((c')^2/3+c'+1\big).
\]
后一个因子与 (7) 互素。故要求在每个 \(h=b=0\) 的旗、
每个 (7) 的根上该系数均非零只需再删真代数集，理由见 §1。
这给出矛盾，完成 \(W=O(R^2)\)。

## 4　排除非零同阶角

设 \(R\to\infty\) 且 \(W=O(R^2)\)。
若 \(|T|/R^3\to\infty\)，则 z,w 行给
\((G_z/R^3,G_w/R^2)\to0\)。取归一极限，\(XD=0\)，
而 \(-5qu^3-6D(u^2+w)=-5pu^3-6X(u^2+w)=0\)。
因此 \(u=w=0\) 于极限。

若 \(T=O(R^3)\)，恢复原变量并按权 \((1,1,1,2,2,2,3)\) 取极限。
\(u\ne0\) 时用 [B-ANGLES §1](B-ANGLES.md) 的记号，
令 \(z=w/u^2,\ t=t_{\rm raw}/u^3\)，该文 b 换名 t。
权七首势除 \(pqu^7\) 后为
\[
              F=R_0+g^\top(U+V)+U^\top M V,
\]
其中 \(U,V\) 是该文两个二维列。驻点必须有 \(F=0\)（权 Euler 恒等式），
且其余六偏导为零。若 \(d_0=\det M\ne0\)，
则 \(K=R_0d_0-g^\top\operatorname{adj}(M)g\)
应在 z,t 上有奇点。若 \(d_0=0\)，则
\(\operatorname{adj}(M)g=0\) 且 \(R_0M_{ii}=g_i^2\)，
后两式由 \(MU=MV=-g,\ F=0\) 和秩至多一得到。
两组方程均在有理数上生成单位理想，见脚本。

若 \(u=0,\ w\ne0\)，未除 \(u\) 的矩阵和列为
\(\left(\begin{smallmatrix}-6tw&-3w^2\\-3w^2&2t\end{smallmatrix}\right)\)
与 \((w^3,0)\)，这里 t 为原归一常数项。
矩阵奇异时不相容，否则约化首势除 pq 为 \(-2tw^6/\det M\)，
在零点有非零 t 偏导。故仍有 \(u=o(R),w=o(R^2)\)。
此时 X,D 至少一个与 R 同阶，若 \(|\alpha|/R\to\infty\)
则由 (3) 的 \(\alpha^3\) 系数同 §3 起首立刻矛盾。
所以 \(\alpha=O(R)\)，(1) 给 \(XD=o(R^2)\)，定理得证。

本目录执行 `python -B b_hzero.py` 和 `python -B b_h_ell.py`，
使用 python-flint、SymPy。见 [复算](b-hzero-replay.txt)。
以上为经典证明加多项式核验，未做端到端 Lean 验证。
