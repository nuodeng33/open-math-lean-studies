# 两个十次族同时变尺度时的实六门提升

取 [交线页](CROSS-LINES.md) 的 23 个高标签
\(\mathcal H^\circ=(S_{14..3},S_1,R_{15..7},R_5)\)，仍令 \(y=S_{13}\)。
另取实参数 \(m,n,\sigma,C_0\)，令
\[
 R_6=m/\epsilon,\qquad R_3=yR_6+C_0,\qquad
 S_2=n/\epsilon,\qquad S_0=\sigma/\epsilon^2.                        \tag{1}
\]
这里 \(\epsilon>0,\ \sigma\ne0,\ (m,n)\ne(0,0)\)。
与 [有界半差十次页](BOUNDED-TEN.md) 的区别是另外三个标签也在移动。
在 \(m\ne0\) 时两类实支的半差首项都满足 \(|q|\asymp\epsilon\)。
在 \(m=0\) 时下述变斜率支满足 \(|q|\asymp\epsilon^2\)。
半差的十次项趋于非零数。

**变斜率实支。** 先任意给定 \(m,n,\sigma\) 如上。
对一般 \(\mathcal H^\circ\)，任意有限 \(C_0\) 及一切充分小的
\(\epsilon>0\)，完整 27 项的正则真逆，按换序只计一次，至少有
\[
 \begin{cases}
  6+\mathbf 1_{\sigma A_9\tau<0}-\mathbf 1_{\sigma<0}, &m\ne0,\\
  5,&m=0\quad(\text{避开所有截距时至少六个}).
 \end{cases}                                                         \tag{2}
\]
实际可按本文给出的实中心逐个计入。中心复数目在两行分别为 263、236。
其中 \(\tau=R_{15},\ A_9=-2[X^{-9}]\sqrt{S/X^{16}}\)。
这里一般高标签的删除集可以依赖指定的三个参数。

**固定斜率实支。** 对联合一般的 \((\mathcal H^\circ,m,n,\sigma,C_0)\)，
每个[固定斜率正尺度形状](BOUNDED-TEN.md)另给一支或三支，
按一个显式三次式的实根数计入，所有 49 个复形状合计 147 个简单复中心。
因此在这个联合一般区域内 (2) 第一行的下界还能加
\[
   \left|{-2\operatorname{sgn}\tau-3\operatorname{sgn}y+
           \operatorname{sgn}(A_9\tau y)}\right|/2 .
\]
各个正则实中心给出邻近完整目标的真逆。
[普通系数轴外区](../J14/README.md) 对 (1) 的远处已经给出真逆，
此处新增有界半差、趋零尺度、两类实交数和正则支的同时控制。
本页不把两个复中心数的和当作原图的完整次数。

## 1. 变斜率的四条倾斜方程

取 [CROSS-LINES (2)–(4)](CROSS-LINES.md) 的 \(t=q/d\)，
\(d=N_{10}>0,\ D=d^2=1/v,\ B=y-4b\)。这里 b 有非零极限。
以 \(\bar S=S-S_0-S_2X^2\) 计算基底输出
\(\bar S L+L^2/4-DU^2\)。实际还要加
\[
    (nX^2/\epsilon+\sigma/\epsilon^2)L+(\eta/\epsilon)P ,
\]
其中读出旗 P 在六次项归一，\(\eta/\epsilon\) 是实际读出倍数。
取 \(t=\epsilon w\)。在第 6、3 行乘 \(\epsilon\) 后各式解析。
记 \(h=D\sigma w^2\)。在 \(\epsilon=0\) 这两行是
\[
 m=Dn+2D\sigma w+\eta,\qquad
 ym=BDn+2D(y-3b)\sigma w+B\eta .
\]
行列式非零，解得 \(w=2mv/\sigma,\ \eta=m-Dn-2D\sigma w\)。
其余行在零处相对于基底只有第八、五项的增加
\[
        Z_8=h+2Dnw+w\eta,\qquad
        Z_5=(y-2b)h+(y-3b)(2Dnw+w\eta).
\]
这里 \(S_2\) 读出的高项用 \(L_6=2Dt+O(t^2)\)、
\(L_3=2D(y-3b)t+O(t^2)\)，七次及以上的新影响均趋零。
因此在原十次形状方程中将 \(R_8,R_5\) 分别减去 \(Z_8,Z_5\) 即可。
根式第十一、十三行不变。第十二、十五行分别增加
\[
 \boxed{\quad \frac{vZ_8}{2}=-\frac{mv(mv-n)}{\sigma},
 \qquad \frac v2\left(Z_5-\frac{y+B}2 Z_8\right)
                  =\frac{bmv(3mv-n)}{\sigma} .\quad}           \tag{3}
\]
四个原主元对 \(R_9,R_8,R_7,R_5\) 仍为 \(-v/2\)。
故形状上的附加非零条件 \(b(5B-y)(3B-y)\ne0\)
只是一般标签的开条件。具体地，在通用关联中可自由取形状
\((a,B,c,v)\)，再解这四个标签，故各个坏集维数严格下降。

## 2. (3) 的次数与定向

当 \(m\ne0\) 时用 [TILTED-TEN](TILTED-TEN.md) 的 \(M=m^2/\sigma\)。
本页比该文的两项分别多一个不超过一次的 v 多项式、
及 b 乘一个不超过一次的 v 多项式。它们不改该文的次数或定向。
这里详细核对无穷远。

* 任意固定 \(v\ne0\) 时，第二行的修正乘 \(t_1^6\) 为 \(O(t_1^6)\)，
  \(t_1=1/a\) 是形状坐标，与半差参数 t 无关。仍有 64 张上界。
  在 \(v\to0\) 时，两项分别为 \(O(1),O(1+|B|)\)，
  与旧的 \(1/v,(3B-y)/v\) 项相比在四组首式权下均低阶。
  在普通的四十张处 B 按权 3 放大，另外三组 B 有界。
* \(v\to\infty\) 时的 44 张和两张中，这些修正的权低于已保留的二次倾斜。
  在余下两组，用倾斜页的 \(w_1=t_1^2 v,\ Y=t_1B,\ \ell=1/v\)。
  额外项在正规化的第二、四行分别为
  \(O(t_1^2w_1^2\ell)\) 和
  \(O((t_1,Y)t_1^2w_1^2\ell)\)，括号指解析理想。
  该页 \(v=\delta^{-4},t_1=\delta^3 T_0\) 时前者的阶为 14，
  后者更高，均高于分母的 12 阶。第二组 \(v=\delta^{-7}\)
  将第四行再除 \(w_1\)，额外项的阶至少为 11，
  高于分母的 4 阶。两组原隐式主元皆保持，计数不变。
* 若 \(m=0\)，两项都为零。固定 v、零端、
  无穷端前两组仍同上。第三组改用原
  [十次 236 次页 §4](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-ten-limits.md)
  的 \(w_1\) 有限非零图。正规化后的新增两项均为 \(O(t_1^6)\)，
  不改决定十八张的四阶项和判定末行的五阶项。

因此两类计数为所述 263 与 236。正尺度有向数在 \(m\ne0\) 时为 (2) 第一行，
在 \(m=0\) 时为 6，后者还须避开命中给定截距的零首项。
形状的简单根、六个高位三角主元和 §1 的两个主元给出解析提升。
当 \(m\ne0\) 时 \(w\ne0\)，故在充分小的正 \(\epsilon\) 上可以回到两门守卫非零
的实际图。若 \(m=0\)，在原来乘过 \(\epsilon\) 的第三行再减去
B 倍第六行。零截面的 w 主元是 \(2Db\sigma\)，故
\(w=\epsilon(C_0-e_i)/(2Db\sigma)+O(\epsilon^2)\)，
因在 \(w=0\) 时两行之差恰为 \(\epsilon(C_0-e_i)\)
（差按目标减实际输出），见[零方向](ZERO-TILT.md)。
一般的截距互异，故最多丢一个中心。
这里使用的是消去其它变量后的零截面，六次读出可随 \(\epsilon\) 改动。对固定这样的 \(\epsilon\)，(1) 对四个自由参数的变换可逆，
隐解对所有高低目标都光滑，完整图满秩。

## 3. 固定斜率的显式三次式

此处令 \(b=t r,\ t=\epsilon w\)，w 有非零极限。
使用 [BOUNDED-TEN](BOUNDED-TEN.md) 的 \(J,\phi,T=2r+J\)。
在其十二个基底余量中，改用本文的 \(\bar S\)，取
\(S_2=S_0=R_6=0,\ R_3=C_0\)，记第八项为 Z，
第三项减去 y 倍第六项再减 \(\phi Z\) 记为 C。
在这个零截面有 \(C=C_0-e_1\)。
用未归一化的旗
\[
  \mathscr P=2u_*w_*(1,A,B_*,C_{\rm flag})+D_*(0,u_*,w_*,l_*),
\]
其中 \(C_{\rm flag}=z-2ay-2bx+6ab\)。读出取 \(t^2 W\mathscr P\)。
在第六项乘 t，第三项减去 y 倍原第六项，余下各行都直接解析。
原八个高行及第五项减 y 倍第八项仍给固定斜率的九个简单主元。
由 [核验式](bounded_ten.py) 可得
\[
 t^2(\mathscr P_8,\ t\mathscr P_6,\ \mathscr P_5,\ \mathscr P_3-y\mathscr P_6)
             \longrightarrow (T+J,T,y(T+J),(T+J)\phi-2T^2).
\]
记
\[
 h=D\sigma w^2,\qquad U=w(m-Dn),\qquad Z'=Z-2Dnw.
\]
沿 \(b=tr\) 有
\(L_1/D=y+t(2U_5-2xy-4r)+O(t^2)\)，
\(L_4/D=1+2(\gamma-x)t+O(t^2)\)，\(L_6/D=2t+O(t^2)\)。
特别 \(L_1-yL_4-\phi L_6\) 的一次系数为 \(-4Dr\)，
因零阶的 B 也随 t 变化。剩余三式为
\[
       Z'=h+(T+J)W,\quad U=2h+TW,\quad C=(2J-3T)h-2T^2W-2(T-J)Dnw.            \tag{4}
\]
记 \(V=w(m+Dn)\)。前两式配合第三式，给
\[
 T=\frac{JV-C}{Z+U},\qquad W=\frac{Z-V+h}{J},\qquad
          J(U-2h)(Z+U)-(JV-C)(Z-V+h)=0.
\]
前两个解回量分别来自 \(C=JV-T(Z+U)\) 及第一、二式之差。
只要 \(J(Z+U)\ne0\)，上述三式与 (4) 通过可逆消元互推。
代入 w 后即
\[
 \boxed{\quad
 C Z-[C(m+Dn)+2JDnZ]w+
 [2J(m^2+D^2n^2)-D\sigma(2JZ-C)]w^2
       -JD\sigma(3m-Dn)w^3=0 .\quad}                              \tag{5}
\]

在联合一般标签上，三次式有三个简单的非零复根。
分母、首项和 \(T(T+J)(T+2J)(2T+J)(T-J)\) 都不消失。
[核验器](ten_transition.py) 在独立参数中检查判别式及各个结式；
固定斜率通用图确可让这些量中的 \(D,J,Z,C\) 自由变化。
具体在 \(B=y\) 的形状上，选 \(v=1/D\)，由
\(\phi=H_5-yH_2,\ J=\phi+xy-z\) 看出 J 对 \(S_{11}\) 的斜率为 \(-1/2\)。
保持这两者时先解第十一行的 \(R_9\)，再用 \(R_8\) 定 Z，
最后解第十三、十五行的 \(R_7,R_5\)。
最后 C 对 \(C_0\) 斜率为 1。
这些一般条件可同时施加在 49 个中心上。
由 (5) 的单性和可逆消元得余下三个主元。
每个实根给正则真门，因固定斜率图的两个守卫仍有原来的非零首项。
不同 w 对应不同的 \(N_{12}/N_{10}\)，且此组 b 趋零，与 §1 的支分开。
本段没有将固定某些特殊增长比例后降次的方程当成三次。

运行 `python -B tilted_ten.py`、`python -B bounded_ten.py`、
`python -B ten_transition.py`，依赖 python-flint 与 SymPy。
各式的符号恒等和尺度已复算。未对全部无界形状作穷尽，未新增 Lean。
