# A 图覆盖整个第十四余式零面

令 \(Y=S^2+R\) 首一中心化，\(S=[\sqrt Y]_+\) 包括常数，
\(\deg S=16,\ S_{15}=0,\ \deg R\le15\)。读出最后模
\(E=\langle1,X,X^2,X^4\rangle\)。写 \(\mathcal A\) 为完整 27 槽内
六乘 A 原图实像的欧氏闭包，置 \(\tau=R_{15},\ I=R_{14}\)。

**定理一。** 对所有实目标，
\[
                     I=0\quad\Longrightarrow\quad Y\in\mathcal A .
\]
这里 \(S\) 和其它余式槽没有一般性或大小限制。
结合[第十五余式零面](README.md)，现在两个坐标超平面的并
\(\{\tau I=0\}\) 都得到覆盖。用齐次平移消去三十一次槽时，
这是在给定中心化坐标中的断言。逼近列不要求保持 \(I=0\)。

**定理二。** 有 \(\tau\ne0\) 时，写
\[
 P=S_{14},\qquad Q=R_{13}/\tau,\qquad x=R_{11}/\tau .
\]
对任何 \((P,Q)\ne(0,0)\)，下式恰有互为相反数的两个实解：
\[
 P=40u^2+116uv-57v^2,\qquad
 Q=39u^2+685uv/6-667v^2/12 .                                  \tag{1}
\]
二者给出相同的
\[
 D_*=\tfrac34 S_{12}-x+
 (11520u^4+75264u^3v+77480u^2v^2-105968uv^3+24869v^4)/96 .
\]
假定
\[
                D_*v(2u-v)(4u-5v)(4u-3v)\ne0 .                 \tag{2}
\]
那么沿 \(I=0\) 的 **\(I D_*>0\) 这一侧**，所有充分靠近的目标都有
至少四个有序正则实 A 原逆，原门均可回读。这是单侧结论。
其余槽可在邻域中一起变动。下文给出允许同时无界的版本。

**来源。** [固定上游的 a-high-norm §2](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-high-norm.md)
在 \(I=0\) 的赋值分析中已给出 (1)，用相反解证明剩余次数为偶数。
这里利用实射影方向的满射性，显式解出原来丢掉的横向目标，
并证明实门可提升和正则性。证明不使用整个复纤维的次数。
[符号核验器](fourteen.py) 独立从多项式除法建方程，保留全部活动目标槽。

## 1. 实二次映射

记 (1) 的右边为 \(\mathcal P,\mathcal Q\)，则
\[
 \det\partial_{u,v}(\mathcal P,\mathcal Q)
                       =(256u^2-4uv+359v^2)/3>0
\]
在原点外成立。由齐次性，原点外不可能同时取零。
对非零目标，\(Q\mathcal P-P\mathcal Q\) 是非零二次型。
它没有重的实零方向，因为若梯度也消失就违反上述行列式。
要看恰有两个不同的实零方向，可连续改变目标方向，从
\((P,Q)=(1,0)\) 出发，此时 \(\mathcal Q\) 不定；
判别式只能穿过重根时变号。沿单位圆半周，\((\mathcal P,\mathcal Q)\)
的辐角严格递增，因其角导数的分子为上述行列式的一半。
两端向量相同，故两条实零方向必须一正一反
（固定直线的穿越数为二，计半开区间）。在正向的一条上，
正的缩放幅度唯一。得 (1) 的两个解。特别，(2) 中的四条坏直线
至多删去四条像射线，\(D_*=0\) 只删去 x 的一个值。

## 2. 一套充分的七行方程

本节使用缩放后的目标 \(S^2+K B\)，\(K>0\)，记 \(r=B_{15}\)。
本节和核验器中 \(B_i\) 都指这个 B 的系数，和原目标的比值在下节对应。
设
\[
 e=X^4+aX^2+bX,\quad D_0=[S/e]_+,\quad Z=[S/e^2]_+,\quad
 T=[X^{-1}]S/e^3,\quad B_*=[X^{-1}]S/e^2.
\]
取完后把 \(D_0,Z\) 的 E 槽清零。定义
\[
\begin{aligned}
 p&=S_{14}-4a,\quad q=S_{13}-4b,\quad
 \ell=TL-B_*/2-r/2,\quad h=\ell+bU+aW,\quad k=\ell-qU-pW,\\
 F&=D_0-LZ+UX^6+WX^5+hX^3,\qquad
 m=[F^2/S]_+/2+G-K/8,\\
 P_0&=F+GX^4+\sum_{i=1,2}
      \left(e_iG+K(S_{12+i}-4e_i)/8-
          ([X^{12+i}](F^2\bmod S)+B_{12+i})/2\right)X^i,\\
 C&=B+P_0^2-2Sm-Km^2,\quad \pi_i=C_i-(D_0)_i C_{12},\quad
 \lambda_i=\pi_i-Z_i\pi_8 .
\end{aligned}
\]
这里 \(e_i=[X^i]e\)。直接乘开可见 \(i\ge13\) 时 \(C_i=0\)，
下方脚本也逐项核对这一点。沿用[位移方程](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-shift-high.md)的行号，取
\[
\begin{aligned}
 E_0&=C_{11},& E_1&=\pi_{10},& E_2&=\pi_9,& E_3&=\pi_7-2b\pi_{10}-2a\pi_9,\\
 E_4&=2W\lambda_6-(\pi_8+LC_{12})k-2UWC_{12},&&&&&&\\
 E_5&=2(U\lambda_5-W\lambda_6),&
 E_6&=2(U\lambda_3-h\lambda_6),&
 E_7&=2(W\lambda_3-h\lambda_5).
\end{aligned}
\]
取 \(0,1,2,3,4,5,7\) 七行等于零。设 \(UWk\ne0\)，置
\[
 \mathcal D=Z+\frac{k}{2UW}(UX^6+WX^5+hX^3),\quad
 \omega=(D_0)_8-L-\frac{2UW}{k},\quad
 T_0=D_0-(D_0)_8Z-\omega(\mathcal D-Z).
\]
前四行决定高槽，后三行给出
\[
 C=C_{12}T_0+C_8\mathcal D\bmod E .
\]
确实 \((\lambda_6,\lambda_5,\lambda_3)\) 正比于 \((U,W,h)\)，
比例为 \((C_8-\omega C_{12})k/(2UW)\)。
于是取 \(M=S+Km,\ N=\sqrt K P_0\)，给 \(M^2-N^2\) 加
\(KC_{12}T_0+KC_8\mathcal D\) 就得到目标。

令 \(A_6,A_5,\chi\) 为 \(\mathcal D\) 的六、五、三次系数，
\(d=S_{14}-a,\ f=S_{13}-b\)。则 \(T_0\) 在 \(12,10,9,7\) 槽分别为
\(1,d,f,S_{11}-af-bd\)，末项等于 \(\chi+A_6 f+A_5 d-2A_6 A_5\)，
这里用到 \(h=(q+b)U+(p+a)W+k\)。另有
\(P_0-T_0-((D_0)_8-L)\mathcal D\in E\)，且常数为零。
\(M-(T_0+\omega\mathcal D)e-((D_0)_8-\omega)T_0\) 只在
\(0,\ldots,6,8\) 次有项。因为 \(M-S\) 有该支撑，
其余只需再查七次，而 \(eZ\) 与 \(D_0\) 的七次项由无穷远除法相同。
故按 [J14 §2](../J14/README.md)，下列两个量非零就能用六个乘法门实际实现：
\[
 H(d-A_6,f-A_5),\ H(a,b),\qquad
 H(i,j)=\chi-A_6j-A_5i+2ij .                                    \tag{3}
\]

## 3. 在 \(I=0\) 旁边解出横向输入

以下把未缩放的目标记为 \(\bar S,\bar R\)，故 \(P=\bar S_{14}\)，
\(Q=\bar R_{13}/\tau,\ x=\bar R_{11}/\tau\)。取小实数 t，
\(\theta=t^3\)，沿 \(\operatorname{sgn}t=\operatorname{sgn}\tau\) 的一侧。
使用 \(t^{32}Y(X/t)\) 作第二节的目标，代入
\[
\begin{aligned}
 S_i&=t^{16-i}\bar S_i,\quad b=1,\quad a=t^2 A,\quad
 L=tu,\quad G=1/(tv),\quad U=t^3 U_0,\quad W=t W_0,\\
 r&=4+t^3 r_3,\qquad K=t^{17}\tau/r,\\
 B_i&=r t^{15-i}\bar R_i/\tau\quad (i<15,\ i\ne14),\quad
 B_{14}=r t^4 D .
\end{aligned}
\]
此时 \(I=\tau\theta D\) 是构造同时给出的横向坐标。
七个未知量取 \(W_0,U_0,r_3,u,v,A,D\)。
把第 0 至 7 行分别乘 \((tv)^{0,1,1,1,2,2,2,2}\)，再除 t 的下列次幂：
\[
                         (4,3,1,3,3,3,5,3).
\]
所得函数在零点正则，且解析依赖于 \(\theta\)。
脚本先构造各行再代换，把 \(\tau/r\) 视作一个自由符号 c。
对每个单项核对 t 的最低指数及其模三剩余，故在特殊目标也不用奇异除法。

置 \(t=0\)，第 2、1、3 行依次有三角主元 \(2,2,-1\)，解得
\[
\begin{aligned}
 W_0&=-v/2,\\
 U_0&=3u^2v-v^3/8-5vA/2+5vP/2-2vQ,\\
 r_3&=-3\bar S_{13}-6Pu+17Pv-12Qv+28u^2v-6uv^2+24uA-24vA .
\end{aligned}
\]
代回第 4、5、7 行并除以 v 得
\[
 \begin{aligned}
 2u^2-15uv+9v^2/2-4A-P+2Q&=0,\\
 24u^2+12uv-5v^2-16A+19P-16Q&=0,\\
 88u^2-28uv-v^2-68A+46P-32Q&=0 .
 \end{aligned}
\]
这些正是 (1) 加上
\(A=10u^2+73uv/3-149v^2/12\)。
对 \(u,v,A\) 的行列式为 \(8(256u^2-4uv+359v^2)\)。
第 0 行为 \(4(D-D_*)=0\)。因此完整七阶系统的导数可逆。
在这个极限解上有
\[
 U_0=5v^2(2u-v)/12,\quad k/t^3=8U_0,\quad
 t^{-2}\big(H(d-A_6,f-A_5),H(a,b)\big)
     \longrightarrow \big(-10v(4u-5v)/3,-2v(4u-3v)\big).
\]
这里 \(A_5\to2,\ t^{-2}A_6\to P-2A-8U_0/v\)。
这同时核对了反解分母和两个门条件。

在两个解上分别用实隐函数定理。对指定符号的充分小 t 有 \(K>0\)，
反解及 (3) 都有效，且 \(dI/d\theta|_0=\tau D_*\ne0\)。
故所述一侧的充分小非零 I 可以实际达到。缩放可逆。
在每个这样的目标处，对全部坐标得到光滑局部右逆，故有序原图正则。
两解不同，因为撤销缩放后四次因子的一次项是 \(t^{-3}\)，它确定 t，
且正号半差的十二次项为 \(\sqrt K\,t^{-4}\)，进一步确定 K。
在缩放后 \(N_4/\sqrt K=G=1/(tv)\) 区分 v 的相反极限。
再对半差换号，得到四个不同的有序逆。带参数的隐函数定理保证邻域可以
同时容许其余坐标变化，紧集上取有限覆盖即可。

令 \(I\to0\)，即得满足开条件的零面点都在闭包内。
这些点在超平面中稠密，因为 \(\tau\ne0\) 时可独立改变
\(\tau,P,Q,x,\bar S_{12}\)。再取闭包，包括 \(\tau=0\)，即得整面。

## 4. 同时允许其它坐标增长

定理二中，令 \((P,Q,x,\bar S_{12},\bar S_{13})\) 取遍满足开条件的某个紧集。
记 \(y=I/\tau\)。存在只依赖于这个紧集的 \(\delta>0\)，只要
\[
  I D_*>0,\quad 0<|y|<\delta,\quad |y|^5|\tau|<\delta,
  \qquad |y|^{n_i}|\bar S_i|,\ |y|^{m_j}|\bar R_j/\tau|<\delta
\]
对下表各槽同时成立，仍有上述四个正则有序逆。
\[
\begin{array}{c|rrrrrrrrrrrr}
 i&0&1&2&3&4&5&6&7&8&9&10&11\\\hline
 n_i&6&5&4&3&4&3&2&2&2&1&1&1\\
 j&3&5&6&7&8&9&10&12\\\hline
 m_j&4&4&3&2&3&2&1&1
\end{array}
\]
在正则化方程中取 \(\theta=y/D\)，再将表中各
\(\bar S_i,\bar R_j/\tau\) 及 \(\tau\) 分别换成新独立参数乘
\(y^{-n_i},y^{-m_j},y^{-5}\)。在替换之前，除过 t 公幂的各行及 \(k/t^3\)
中每个单项的 \(\theta\) 指数都不小于表列权重按重数计的总和，
见脚本的逐单项检查。因此替换后在 \(y=0\) 仍正则，r 和 D 都不为零。
全部新参数为零时，仍是前述极限方程和同一个可逆导数。
缩放后的门条件也正则延拓，因为除去 \(t^2\) 后额外只读
\(t^3\bar S_{11},\bar S_{13},P\)。再次使用带参数隐函数定理与紧性。
所选一侧的 \(y/D\) 与 \(\tau\) 同号，故 K 仍为正。

**复验。** 在本目录用 Python 3.12、python-flint 0.9 执行
`python -B fourteen.py`，保留断言。此处是经典证明与有理多项式恒等式核验。
另用只依赖 mpmath 的[独立原门回放](fourteen_replay.py)，
命令为 `python -B fourteen_replay.py`。取 \((\tau,D_*)=(\pm2,\pm2)\)
四种目标，在八支上分别取两种末门次序。145 位精度下，撤销缩放后
27 个活动槽的最大绝对误差低于 \(2.5\cdot10^{-114}\)。
这是数值交叉检查，两定理的依据是前述恒等式和隐函数定理。
没有给出整条 A 图的 Lean 形式化。零面及其单侧邻域仍不足以判定
\(d(6)=30\) 或 32。
