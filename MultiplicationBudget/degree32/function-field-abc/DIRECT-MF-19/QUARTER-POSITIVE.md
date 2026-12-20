# 四分之一次尺度的正二次余项

沿 [JOINT-BOUND](JOINT-BOUND.md) 的三图联合闭包 \(\mathcal U\)、\(x=S_{14},y=S_{13},H=xy-4S_{11}/3\) 和 \(\mathfrak m=m_q-yx^2D_q/32\)。
定义
\[
\begin{split}
65536\,Q_*={}&192S_{12} y^2x^2-48S_{12}x^5-112y^4x-124y^2x^4\\
 &+1024y^2S_8-4096yS_5+17x^7+256x^3S_8-4096xS_4+16384S_2 .
\end{split}
\]

**定理。** \(H=0,\ Q_*>0\) 的每一点都在 \(\operatorname{int}\mathcal U\) 中。尤其当
\[
    e=X^4+aX^2+bX+c,\qquad
    S=e^4+l e^2+n e+\gamma X^2+\beta X+\eta ,
\]
有 \(H=0,\ Q_*=\gamma/4\)。所以 \(\gamma>0\) 时，全部活动余式任意，每点均有全维邻域。本页不要求 \(D_q\) 或 \(\mu\) 的符号，亦不要求任何低标签的一般性。结论是闭包内点。

## 1. 联合条件给出半正定约束

否则取一列联合闭包外的点趋于上述墙点。由 [H-ZERO](H-ZERO.md) 可令 \(H\ne0\)，设
\[
 N=|H|^{1/4},\quad
 (\xi,\zeta,A,B,C)=
 \left(\frac{D_q}{-4N^2},\frac{b_*}{-4N^3},
       \frac{H\mathfrak m}{16N^6},\frac{H\mu}{16N^5},\frac{Q_*}{16}\right).
\]
由 [JOINT-BOUND §§1,4](JOINT-BOUND.md) 与 [H-QUARTER-SCALE](H-QUARTER-SCALE.md)，五量有界，\(D_p\to0,\ \tau=R_{15}=o(N),\ R_*=R_{11}-3(xR_{13}+yR_{14})/4\to0\)。令符号 \(\sigma=\operatorname{sgn}H\) 固定，取收敛子列，五量极限仍用原记号，特别 \(C>0\)。

由 \(\tau=o(N)\)，[四次旗页 §1](QUARTIC-FLAG.md) 的 \(T=1/N\) 最终成立。其 (4) 的四个极限是
\[
                  (p,m,w,u)=(16\sigma\zeta,-64A,0,0).
\]
由该页 §3 和 [QUARTIC-COVER](QUARTIC-COVER.md)，若 \((p,m)\ne(0,0)\) 且 \(m\le p^2/8\)，就已有实际 B 或 C 真逆。故 \(A=\zeta=0\) 或 \(-2A>\zeta^2\)，以下只需
\[
                              -2A\ge \zeta^2 .                         \tag{1}
\]

## 2. q 轴首式

在 [H-OCTANT §1](H-OCTANT.md) 的六行矩阵中，常数列前插入
\((0,1,r,-4,4,4-8r)^t\)，记新矩阵为 \(L=L(\delta,r)\)，取
\[
 \begin{gathered}
 \mathcal R=[17,250]\times[.75,.87],\quad
 h=rP-4\theta/3,\quad Z=-h,\\
 L(\theta,P,W,D,E,V,v,Q,1)^t=0 .                                     \tag{2}
 \end{gathered}
\]
取 \(u\ne0,\ Z>0\)，首式使用五个约束
\[
       D=\xi/u^2,\quad E=\zeta/u^3,\quad V=A/(hu^6),\qquad
       v=B/(hu^5),\quad Q=C/(h^2u^8).                               \tag{3}
\]

说明与原七行的关系。沿 [H-QUARTER-SCALE §1](H-QUARTER-SCALE.md) 的 q 轴取
\[
 k^3=\delta,\quad k>0,\quad U=Nu,\quad
 t=\frac{H}{-4k U^3 h}.
\]
此处 \(t/N\) 有限非零。保持 \(U_c=U/t\) 有限非零，
按该页的双幂界只取 N 净次数为零的项，去掉含 \(D_p\) 的项和
\(\tau/N\) 项。具体计算可将 t 置一、U 换为 \(U_c\)。
仍由第 2 号行解出 \(G_0=1-r/2+\delta(4-3r)/8\)，主元除 \(U_c\) 后为 2。
余下六行各除原来的非零乘子后，末行再减第 1 行的
\(kyx^2/(32U_c)\) 倍，行号从零起。此时 m 列用 \(\mathfrak m\) 替换 \(m_q\)，
恰得 (2)，另有首行的加项 \(-R_*/(4U_c^3)\)，其极限为零。
新列系数为 \(k^2Q_*/U_c^2=C/(h^2u^8)\)。其它四项由同一页 (3) 直接得到。
[程序](quarter_positive.py) 由原七行验证上述权、列、行变换以及定理中的 \(Q_*\) 恒等式。
在 \(u,h\ne0,\delta>0\) 的紧域上，实际行向首式一致收敛。

## 3. 四维拓扑度和形状边界

添 \(4\theta/3-rP-Z=0\)，用 (2) 连同此式解
\((\theta,P,W,D,E,V,Z)\)，系数行列式记为 G。写 \(w=-v\)，用克拉默法则记
\[
    G\, i=i_w w+i_Q Q+i_1,\qquad i=D,E,V,Z .
\]
下列符号由 §4 验证。

* 整个 \(\mathcal R\) 上 \(G,D_Q>0\)。
* 在每个边界点都存在一个实数 l，使 \(Z+lE+l^2V/2\)
  在以上 \(w,Q,1\) 三列中的分子全负。

固定 \(\rho=\pm1\) 使 \(\rho B=|B|\)，允许 \(B=0\)。把 \(Q,Z\ge0\) 作为自由量，令
\[
 \begin{gathered}
 s=(QZ^2/C)^{1/8},\qquad 0\le\lambda\le1,\\
 D=\lambda\xi s^2,\quad E=\lambda\rho\zeta s^3,\quad
 V=-\lambda A s^6/Z,\qquad w=\lambda |B|s^5/Z .                    \tag{4}
 \end{gathered}
\]
后两项分别带 \(Z^{1/2},Z^{1/4}\)，在 \(Z=0\) 以零延拓。
将 (4) 代入四个克拉默等式，两端移到同一边，得到 \((\delta,r,Q,Z)\) 的四行连续同伦。
每个零点有 \(w,Q,Z,V\ge0\)，由 (1) 有
\[
 E^2\le 2ZV,\qquad Z+lE+l^2V/2\ge0\quad(l\in\mathbb R).
\]
故不能碰到 \(\partial\mathcal R\)。

所有同伦零点一致有界。否则令 \(R=\max(Q,Z)\to\infty\)，有
\(s=O(R^{3/8}),\ D=O(R^{3/4}),\ w=O(R^{7/8})\)。
由 \(D_Q>0\) 及第一克拉默等式得 \(Q=o(R)\)。
又 \(G>0\) 给 \(Z=O(1+w+Q)=o(R)\)，矛盾。

当 \(\lambda=0\) 或 \(QZ=0\) 时，\(D=E=V=w=0\)。所以
\[
 Q=-D_1/D_Q,\qquad
 F_i=(i_1D_Q-D_1i_Q)/G,\qquad
 F_E=F_V=0,\qquad Z=F_Z/D_Q.                                      \tag{5}
\]
§4 证明 (5) 的两形状行零点紧含于一个小矩形，总度为 \(\pm1\)，且 \(D_1<0,F_Z>0\)。
因此 \(QZ=0\) 没有零点。在 \(\lambda=0\) 时以 \(D_Q,G\) 作主元消去 \(Q,Z\)，
其它两行只差非零定号乘子，四维拓扑度绝对值仍为一。
在正象限内用充分大的盒截断，同伦不触边，故 \(\lambda=1\) 也有非零度。

此时 \(u=\rho/s\) 恢复 (3)。在终点的紧零集附近，添回七个线性解和 (4)
或反向消去这些变量，都只用 \(G\)、单位主元及
\(\partial_u(C/(h^2u^8))=-8Q/u\ne0\)，符号固定。这里始终先取终点，
无需对 \(Z=0\) 的延拓求导。等价地，可在各次消元后保留被消行的残差作新坐标，
把余行中的这些坐标同伦到零，再用乘积度。
恢复首式的第 2 号行和 \(H=-4tkU^3 h\) 的主元同样非零定号。
故实际行在所取紧域上充分接近时仍有实解。回到原变量，
\(K=k/t^2>0\)，强轴变量为 \(U/t^3\ne0\)。按 [H-RANK](H-RANK.md) 即得 A 闭包解，矛盾。

## 4. 有理核验

在本目录保留断言运行 `python -B quarter_positive.py`，使用
[固定上游](radial_six.py)、SymPy 和 python-flint。
二项展开用 [H-HALF](H-HALF.md) 的整数方法，取 \(10^{-10}\) 网格。
整框单次展开即验证 \(G,D_Q>0\)。在四边上中分，逐段选取 \(l\) 为整数的百分之一，
检验 \(Z_j+lE_j+l^2V_j/2<0\) 对 \(j=w,Q,1\) 同时成立。
左右下上四边的段数依次为 9、1、20、6。

(5) 的三个除法均核验整除。取小矩形中心
\((295069348770,7915862880)/10^{10}\)，两半径 \((10^5,100)/10^{10}\)。
从整框交替中分，直至某一形状行严格定号或子框严格落入小矩形内部，共 833 个末框。
在小矩形验证 \(D_1<0,F_Z>0\)。
用中心处两形状行的雅可比逆左乘，验证各分量在相应两边分别负、正。
直线同伦至中心位移即得度的绝对值为一。
全程使用闭框符号，不需要浮点数判定，不声称根唯一。
