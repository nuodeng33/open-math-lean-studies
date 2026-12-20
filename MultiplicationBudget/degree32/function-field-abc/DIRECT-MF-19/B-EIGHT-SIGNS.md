# 联立八行的实有向数，及任意一般靶上至少六个简单实解的旗域

固定首一中心化 Y 与 B 图的两旗 \(A,B\)，取
[七余式](B-SEVEN.md)及[第一商条件](B-EIGHT.md)。
记
\[
 p=A-2k,\quad q=B-2l,\quad h=\chi-Al-Bk+2kl,\qquad
 \beta=pq/h,\quad \gamma=(h-2pq)/6,\quad R=Q_*/3 ,
\]
其中 \(Q_*\) 在 \(\alpha=0\) 取值，R 是[有限极点页](B-EIGHT-POLES.md)
中的二次式 S 在其驻点的值，不是 Y 的多项式余式。
用 \(K_+(\beta)\) 表[无穷角表](B-ANGLES.md)中正端上
\(\mathcal H>0\) 的七阶 Hessian 指标之和。
下面按列 \((u,v,d,w,s,e,t,\sigma)\)、行 \((\nabla\Phi,\mathcal H)\) 定向。
改用末列 \(\theta\) 要整体反号。

**实计数定理。** 对一般的 Y、A、B，以所有实际有限实根的 Jacobian 符号求和。
取 \(D_g=-2\) 若 \(hR>0\)，取 \(D_g=-4\) 若 \(hR<0\)，则
\[
 \boxed{\displaystyle
 I_8=D_g+2(1-\operatorname{sgn}(hR))\mathbf1_{R\gamma>0}-2K_+(\beta).}    \tag{1}
\]
一般性包括八行页和极点页的条件以及角表的有限例外。
此有向数永不为正。只有在 \(hR<0,\ \beta>\beta_*\) 时为零，
其中 \(\beta_*\simeq11.5836708721\) 是角表最后一个切值。
即使有向数为零也不推出无解。在其余开区内至少有两个不同的简单实根。

特别地，\(\beta\) 在包含 \(7/5\) 的角表区间内时 \(K_+=3\)，
于是至少有六个简单实根，若 \(hR>0\) 则至少八个。
对**每个一般 Y** 都有这样的两旗开域，且这些根匹配的是原目标的全部余式，
并在同一 P 上配平第一商条件。确实
\[
 h=5pq/8-(S_{14}S_{13}-4S_{11}/3)/2,\qquad S=[\sqrt Y]_+ .
\]
当括号非零，任一非零 p 均可选 q 令 \(\beta=7/5\)，
\(p=4A-2S_{14},q=4B-2S_{13}\) 是独立仿射坐标。
所以该角区间的原像含开集，在一般 Y 上可避开全部真代数例外。
这里的 \((1.33675\ldots,1.47122\ldots)\) 是一个区间，
不声称选定某一点自动避开其它代数例外。

## 1　零点和两个符号的关系

取一般 \(\sigma\) 上全部实七行解的
\[
 \nu=\operatorname{sgn}\det\operatorname{Hess}_{u,v,d,w,s,e,t}\Phi,\quad
 d(\sigma)=\sum\nu,\qquad Z(\sigma)=\sum\nu\,\operatorname{sgn}\mathcal H .
\]
由八行页，一般资料上的有限八行解全部横截，且在这些解上也能要求
\(\sigma\ne0,\ \det\operatorname{Hess}_7\Phi\ne0\)。
确实总八行关联有八个标签主元而不可约，这两个额外多项式
均不恒零，见同页有限域见证的 \(\sigma\) 检查和前七个消元主元。
其坏集投影维数严格下降。

非零 \(\sigma\) 紧段内七行零关联固有。若 \(\mathcal H\) 无零，
可按其正负在互不相交的邻域内分别取实度，故 Z 不变。
遇到横截八行解，沿该七行近支，八阶行列式为七阶行列式
乘 \(\mathcal H\) 关于 \(\sigma\) 的全导数。
所以 Z 的跃变量恰为两倍八行局部度。多点同高时相加即可。
d 在这些紧段上恒定，不受 \(\mathcal H\) 变号影响。

## 2　计算两端和有限极点

由[有限极点页](B-EIGHT-POLES.md)，记 \(\Delta_0\) 为
\(\sigma\) 过零从负侧到正侧的差，则
\[
  d(+\infty)-d(-\infty)=\Delta_0d=-2D_g+4\operatorname{sgn}(hR)\mathbf1_{R\gamma>0},
  \qquad \Delta_0Z=-4\mathbf1_{R\gamma>0}.
\]
因为 22 个一次极点上 \(\mathcal H\) 和 \(\nu\) 同时翻号，二者的乘积不跳。
另两个二次极点上 \(\mathcal H\) 趋于非零的 \(-6hR/5\)。
有限支没有在该处的八行零点。

在两端，[统一权界及二次放大](B-GROWTH.md) 排除所有
\(\mathcal H>0\) 且伸缩后 \(u,w,t\) 同趋零的支。
其余正号支由[角表](B-ANGLES.md) 穷尽。
\(\theta\to+\infty\) 对应 \(\sigma\to-\infty\)；相反端上的 \(\nu\)
反号而 \(\mathcal H\) 同号。因此
\[
 Z(+\infty)=-2K_+-d(+\infty),\qquad Z(-\infty)=2K_+-d(-\infty).
\]
代入 \(2I_8=Z(+\infty)-Z(-\infty)-\Delta_0 Z\) 即得 (1)。
当 \(hR>0\) 时为 \(-2-2K_+\)，当 \(hR<0\) 时，
若 \(\beta<1/2\) 则为 \(-4-2K_+\)，若 \(\beta>1/2\) 则为 \(-2K_+\)。
再用角表即可读出零区。

## 3　范围与复验

达到的复次数 5292 本身是偶数。这里的实解下界来自对同一条曲线
上的无穷端和有限极点一起计数。未对非一般资料声称根的简单性，
也未推断剩余两条商相容式在这批实根中必有共同零点。
证据为经典证明和精确算术，未使用 Lean。

在本目录执行

~~~sh
python -B b_seven.py
python -B b_eight.py
python -B b_g22.py
python -B b_g2.py
python -B b_growth.py
python -B b_angles.py
~~~

依赖 python-flint 0.9.0、SymPy。
[本轮输出](b-eight-replay.txt) 中角表依次为样本、非塌缩实角数、全体角指标和、
正号角数、正号角指标和；临界值的小数仅供定位。
