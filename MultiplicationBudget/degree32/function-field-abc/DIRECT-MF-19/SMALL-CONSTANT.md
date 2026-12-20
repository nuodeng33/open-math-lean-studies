# 同一常数投影的小 K 奇次族

固定 [CONSTANT-FIBRE](CONSTANT-FIBRE.md) 的一般 26 个实标签，
只让平方根常数 \(s=S_0\) 变动。沿用
\(y=S_{13},\ m=3S_{14}S_{13}-4S_{11},\ \tau=R_{15}\) 及
\(A_9=-2[X^{-9}]\sqrt{S/X^{16}}\)，均非零。

**定理。** 对每个充分小的指定 \(K=q^2>0\)，在
\[
             |L|\asymp 1/K,\qquad g/L^2\to1
\]
的下述中心有十三条互异的复解析近支，实支数为奇数。
每条实支给一组正 q 的正则 A 真逆，同时命中全部 26 项及给定 q。
十三支是这一组中心的计数，不是整图的投影次数。
和[大 K 共振族](RESONANT-FIBRE.md)相比，只须固定相同的标签，
没有额外符号条件。

具体地，令 \(d\) 为式 (5) 一处根上的 \(p\beta\)。
此处的 d 仅指该乘积，k 则始终指 DIVISION 的旗量。
小 K 时
\[
 K L\longrightarrow \frac{4\tau}{d-m},\qquad
 K k\longrightarrow\frac{\tau(3d+m)}{2(d-m)},\qquad
 K^3s\longrightarrow-\frac{512 A_9\tau^3}{(d-m)^3(3d+m)}.            \tag{1}
\]
这些极限全非零。另有一条不依赖选根的关系。对任意预定有限值 \(s_*\)，
定义 \(\mathcal E=k(s-s_*)\)。在上述小 K 实支与大 K 共振实支上分别有
\[
   \lim_{K\to0}\frac{\mathcal E}{L^4}=-A_9,\qquad
   \lim_{K\to+\infty}\frac{\mathcal E}{L^4}=\frac{3A_9}{2}.             \tag{2}
\]
大端的等式来自共振页的 \(tk\to m/2\) 与 \(Y_*/t\to3A_9/2\)。
**只在一条共同的连续曲线上**才能用介值定理。
这里没有证明这两群中必有两支相连，也没有控制 \(\mathcal E\) 的全部极点。

[固定上游的零尺度分析 §2](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-shift-zero.md)
已出现 \(p\beta-4R_{15}/\ell\) 的尺度关系及 \(A_9\) 的消差。
该页用有限的 s 作排除。本页允许 s 发散，保留另外六个方程，
在除法坐标中算出十三次及 (1)。

## 1. 两次降阶

用 [大 K 共振页 §2](RESONANT-FIBRE.md) 的
\(E,A,B,P,G_*,J_*,Y_*\) 及原 \(D_2,D_1,J\)，改令
\[
 t=1/L,\quad U=u/(pL),\quad V=w/(\beta L),\quad \gamma=g/L^2,
 \quad d=p\beta,\quad r=T/d,\quad h=\tau/(KLd).
\]
这里 h 是新的标量，和多项式 V 的三次系数无关。
保持 \(p,\beta,h\) 为参数时，令 \(K=t\,\tau/(hd)\)，
\(B_i=R_i/K=t^{-1}hdR_i/\tau\)。先用
\(z=3xy/4+(r-3/4)d\) 把 r 视作独立量。在中心
\[
          (U,V,\gamma,r)=(-1/2,-1/2,1,1/2+h) .                       \tag{3}
\]
原四个高行的 t 零次项依次是
\[
 d(2UV+h-r),\quad p(2\gamma U+1),\quad
 \beta(2\gamma V+1),\quad
 d\big((3-2\gamma)(U+V)+8UV-2\gamma r+\gamma h+h\big).
\]
在 (3) 对 \((U,V,\gamma,r)\) 的行列式为 \(-4h d^3\)，
只用 \(hd\ne0\)。记 \(Q_i=[t^i]Q\)，方括号单用代表 (3) 求值。
置 \(a_0=[A_1],b_0=[B_1],e_0=[E_1],f_0=[P_1]\)，
\[
 c_0=(\beta a_0+p b_0)/2+f_0-2e_0,\quad
 u_0=(c_0-h\beta a_0)/2,\quad v_0=(c_0-hp b_0)/2,\quad
 v=(u_0,v_0,c_0,-u_0-v_0+h e_0).
\]
解的四个分量等于 (3) 加上 \(tv/(hd)+O(t^2)\)。
恢复给定 \(S_{11}\) 要求 \(4rd=3d-m\)，在零阶仍以主元 \(4d\)
确定 \(h=(d-m)/(4d)\)。若用 K 作为自变量则 \(t=Khd/\tau\)，
同一隐解成立。

令
\[
 H_*=J_*-pE/2+(x+p)(pB-\beta A)/4-hdA .
\]
有 \((G_*)_0=0,\ [(G_*)_1]=[(H_*)_1]=0\)，
\((H_*)_0\) 的值及对上述四量的梯度在中心均为零。
故代入高四行解后，两式都可除以 \(t^2\)。除后的首式分别乘 \(hd,(hd)^2\)
得
\[
 \mathcal G=[D_v(G_*)_1]+hd[(G_*)_2],\qquad
 \mathcal J=[D_v^2(H_*)_0]/2+hd[D_v(H_*)_1]+(hd)^2[(H_*)_2] .           \tag{4}
\]
\(D_v\) 是只对四个变量求导的常向量微分。前述消项对每个 h 恒成立，
因此求 (4) 时不用对恢复的 h 求导。
另有 \( [tk]=d(1-h)/2,\ [Y_*]=0,\ Y_*/t\to-A_9\)。
代回 \(s=t^{-4}Y_*/(tk)\) 即为 (1)–(2)。

## 2. 小尺寸的两个三次式

在 (4) 代 \(h=(d-m)/(4d)\)。令 \(\alpha=A_9/16,\ a_*=64A_9\)，
\[
\begin{aligned}
 \ell&=-3x^2y/2-5xm/2+12y S_{12}-16S_9,\\
 n&=7x^3/2-12x S_{12}-6y^2+16S_{10},\\
 \overline J&=\frac{\mathcal J+(x+p)(d-m)\mathcal G/32}{d-m},\\
 P_0&=[p^2\beta]\mathcal G/\alpha,\quad Q_0=[p\beta^2]\mathcal G/\alpha,\quad
 D_0=32[p^2\beta]\overline J/\alpha .
\end{aligned}
\]
这里只以 \(d=p\beta\) 为记号，\(\mathcal G,\overline J\) 已是 p、\(\beta\)
多项式。直接消项后，两式 \(\mathcal G/\alpha,\ 32\overline J/\alpha\)
依次为
\[
\begin{aligned}
 F&=2\beta^3+yp^3/2+\ell p+n\beta+(p\beta-m)(-p^2+P_0p+Q_0\beta),\\
 J_0&=(p\beta-m)(-p^3/2-2\beta^2+P_0p^2-2Q_0p\beta+mQ_0-n+D_0p)-a_*p .
                                                                    \tag{5}
\end{aligned}
\]
两式各自对 \(\beta\) 至多三次。[核验器](small_constant.py) 从原除法式
证明这些恒等式，尤其没有假定 \(R_{14},R_{13},R_{11}\) 的比值，
它们在 (5) 中自动消掉。固定 \(x,y,m,S_{12},S_8\) 后，
\(\ell,n,A_9,\alpha P_0,\alpha Q_0,\alpha D_0\)
对 \(S_9,S_{10},S_7,S_5,S_6,S_3\) 的主元依次是
\(-16,16,-1,-1/4,1/4,1\)。所以可用一般的 (5) 系数作检验。

## 3. 十三个中心，且有一侧的实数目为奇数

令
\[
 U(p)=p^{-2}\operatorname{Res}_{\beta}(F,J_0),\qquad
 V(d)=d^{-8}\operatorname{Res}_{p}
             (p^3 F(p,d/p),p^2J_0(p,d/p)).
\]
这两个正规化结式均为十三次多项式，且
\[
        [p^{13}]U=9y/4,\quad [d^{13}]V=243/2,\qquad
                         V(m)=2y^2 a_*^6 m .                       \tag{6}
\]
具体地，对正 p 趋于无穷，F 的三根一根趋于 \(y/2\)，另两根等价于
\(\pm p^{3/2}/\sqrt2\)。在它们上面 \(J_0\) 分别等价于
\(-yp^4/4,\ \mp 3p^{11/2}/(2\sqrt2)\)。
乘积再乘 \(2^3\) 即给第一结式首项。\(p=0\) 时，
F 的三个根为 0 及 \(2\beta^2+n-mQ_0=0\) 两根，一般互异，
后两点也使 \(J_0=0\)，故结式至少含 \(p^2\)。

对第二式，记 \(F_d=p^3 F(p,d/p), J_d=p^2J_0(p,d/p)\)，即
\[
\begin{aligned}
 F_d&= yp^6/2-(d-m)p^5+(\ell+P_0(d-m))p^4+
          (n+Q_0(d-m))d p^2+2d^3,\\
 J_d&=(d-m)(-p^5/2+P_0p^4+D_0p^3+
                 (mQ_0-n-2Q_0d)p^2-2d^2)-a_*p^3 .
\end{aligned}
\]
当 d 趋于正无穷，一根 \(p\sim2d/y\)，其它五根满足 \(p^5\sim2d^2\)。
前者 \(J_d\sim-16d^6/y^5\)，后五者均有 \(J_d\sim-3d^3\)。
乘积再乘 \((y/2)^5\) 给第二结式首项。取 \(d=m\) 时
\(J_d=-a_*p^3\)，取六根乘积直接给 (6)。

验证 \(d^8\) 的因子时取 \(d\to0^+\)。一般有两根趋于非零数，
两根满足 \(p^2\sim-(n-mQ_0)d/(\ell-mP_0)\)，余下两根
\(p^2\sim-2d^2/(n-mQ_0)\)。上述各次根数都由按所列尺度代入后
非零根简单、数目加足得到，允许非实根。中间一对使 \(J_d=O(d)\)。
最后一对展开为 \(p=d(c+O(d))\)，
\((mQ_0-n)p^2-2d^2=O(d^3)\)，故 \(J_d=O(d^3)\)。
因而总阶至少为八。

取 \((y,m,\ell,n,P_0,Q_0,D_0,a_*)=(-1,3,2,4,5,7,9,11)\)。
脚本以有理数计算，U、V 均无重根且不以零为根，
V 避开 \(-m/3,m/9\)，两原式也没有 \(\beta=0\) 的公共根。
这些都是非空开条件。每个非零 U 根给唯一简单中心，
因为 F 除以 2 为首一，乘 \(J_0\) 的行列式在简单零点处局部余核长一。
同样从 V 读回得到的中心完全相同。
十三为奇数，故至少一个中心实，并且
\(d/m<1\) 的实中心个数为奇数，\(d/m>1\) 的为偶数，
后两项由 (6) 在 m 和两端的符号得出。

两门守卫乘 \(4t^2uw\) 后的极限为
\(d^2h(1+h/2)\) 和 \(3d^2 h^2/2\)，均非零。
由 \(d\ne0,m,-m/3,m/9\)，可用 \(u,w,k\) 回读。
(3) 的四主元、恢复 h 的主元和简单交点给每个中心的实或复解析近支。
实根处 \(s\) 对 K 的导数由 (1) 得到非零的 \(K^{-4}\) 首项。
所以每个实支对原 27 项有光滑局部右逆，得到所称正则性。

运行 `python -B small_constant.py`，依赖 [constant_fibre.py](constant_fibre.py)、
[division.py](division.py)、python-flint 和 SymPy，须保留断言。
这里没有覆盖所有小 K 尺度，未将首项异号当成完整解，未新增 Lean。
