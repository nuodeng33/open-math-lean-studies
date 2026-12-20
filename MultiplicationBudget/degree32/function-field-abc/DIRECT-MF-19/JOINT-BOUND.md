# 四个余式方向与可变四次旗的合成

沿[三图联合页](QUARTIC-FLAG.md)，记 \(\mathcal U\) 为三图闭包的并。
取 \(Y=S^2+R\)，\(H=xy-4S_{11}/3,\ x=S_{14},\ y=S_{13},\
 \tau=R_{15}\)。在任意固定紧集上用
\[
        h=|H|,\qquad \mathfrak m=m_q-yx^2D_q/32,\qquad
        r=R_{11}-3(xR_{13}+yR_{14})/4 .
\]
当 \(h>0\)，再置
\[
 \begin{aligned}
 T&=\max\left(h^{-1/5},\,\frac{|b_*|}{h},\,
       \sqrt{\frac{|\mathfrak m|}{h}},\,
       \left(\frac{|\tau|}{h}\right)^{1/3},\,
       \left(\frac{|r|}{h}\right)^{1/4}\right),\\
 \delta&=hT^4,\qquad m_-=\max(0,-\operatorname{sgn}(H)\mathfrak m).
 \end{aligned}
\]
这里 T 的定义只在已选定的有界集内使用。

**联合定理。** 每个 \(Y\notin\operatorname{int}\mathcal U,\ h>0\)
都必须同时满足
\[
 \begin{aligned}
 \delta &\le C\max\{h^{1/5},|r|,m_-^2/h\},\\
 |\tau| &\le C\max\{(h\delta)^{1/3}, |r|^{1/2}(h\delta)^{1/4}\},\\
 |\tau| &\le C'(h\delta)^{5/18}
          \le C''\max\{h^{5/17},m_-^{5/9}\}.                         \tag{1}
 \end{aligned}
\]
由 \(\delta=O(1)\)，不加符号限制时已有 \(|\tau|=O(h^{5/18})\)。
当 \(H\mathfrak m\ge0\) 时直接得 \(|\tau|=O(h^{5/17})\)。
第 4 节用二阶展开证明同一 \(5/17\) 的界对两种符号都成立。
第一行还限制了 \(b_*\) 与两项余式的相对大小。

## 1. 同一列上的两个尺度

由[三图联合定理](QUARTIC-FLAG.md)及[四余式定理](TAIL-FOUR.md)，
在联合非内点上
\[
        |\tau|=O(h^{1/4}),\qquad |r|=O(|\tau|^{1/5}).                 \tag{2}
\]
由[余式尺度](H-QUARTER-SCALE.md)，其 Q 为 \(O(h^{1/4})\)，故
\[
 b_*=O(h^{3/4}),\qquad \mathfrak m=O(h^{1/2}),\qquad
 D_q=O(h^{1/2}),\qquad \mu=O(h^{1/4}).
\]
另有 \(D_p=O(h^{2/5})\)。
所以 \(T=O(h^{-1/4}),\ \delta=O(1)\)，且以下参数都有界
\[
      p=-4b_*/(HT),\quad m=-4\mathfrak m/(HT^2),\quad
             w=-2\tau/(HT^3),\quad u=-2r/(HT^4).
\]
只须在联合闭包外用列反证，再按连续性取极限。
不等式失效时都可取 \(h\to0\)。若 \(T\delta=hT^5\to\infty\)，
T 的第一项不能取到最大值，其余四项给
\(\max(|p|,|m|,|w|,|u|)\ge2\)。以下均可取子列令四量收敛。

若第一行不成立，可取该行左端与右端最大值之比趋于无穷。
于是 \(T\delta\to\infty,\ u\to0\)，且 m 的极限非正。
若 w 极限非零，用[可变尺度第一层](B-QUARTIC-VARIABLE.md)和
[全方向覆盖](QUARTIC-COVER.md)。若 w 极限为零，
则 \((p,m)\) 的极限非零且 \(m\le p^2/8\)，仍能用同一定理。
两者均给真逆，矛盾。

若第二行不成立，可取实际 \(\tau\ne0\)，满足
\[
      T\delta |w|^3=\frac{8|\tau|^3}{h\delta}\to\infty,\qquad
        \frac{|u|}{w^2}=\frac{\sqrt{h\delta}\,|r|}{2\tau^2}\to0 .       \tag{3}
\]
故 \(T\delta\to\infty,\ u\to0\)。如上，除非极限
\(w=0,\ m>p^2/8\)，均给出真逆。在该剩余情形中 m 有正下界。
取 \(\lambda=|w|\to0\)，则
\[
  K=\pm1,\quad U=u/\lambda^2\to0,\quad
  k=(T\delta\lambda^3)^{-1/12}\to0,\quad
             V_*=-2\rho_{31}/(HT^5\lambda^3)\to0 .
\]
因 \(\rho_{31},\psi_{11}\) 有界，所有[可变尺度小层](B-QUARTIC-VARIABLE.md)条件成立。
\(K^2>4mU\) 在极限严格，故仍有真逆，矛盾。

最后由第二行和 (2)，小量 \(h\delta\) 下
\[
  |\tau|\lesssim\max((h\delta)^{1/3},|\tau|^{1/10}(h\delta)^{1/4}),
\]
给第三行首个不等式。在第一行用 \(|r|\lesssim|\tau|^{1/5}\)
得到
\[
 h\delta\lesssim \max(h^{6/5},h|\tau|^{1/5},m_-^2).
\]
中间项最大时，由 \(|\tau|^{18/5}\lesssim h\delta\) 即得
\(|\tau|^{17/5}\lesssim h\)，其它两项直接给界。
因此 \(h\delta\lesssim\max(h^{18/17},m_-^2)\)，完成 (1)。

## 2. 两个墙与一个全局外区

[原七式](ODD-SURFACE.md) 和[原九式](ODD-FOUR.md) 可同时加强。
在 \(H=0\) 或 \(y=0\) 处，任何联合非内点还必须有
\[
                  R_{15}=R_{14}=R_{13}=R_{12}=R_{11}=0 .             \tag{4}
\]
故两面上分别有十二个、十四个独立等式。
确实，在 \(y=0\) 的非内点先有 \(H=0\)；
然后由 (2) 和四余式定理即得。R 的五项对普通系数均有独立主元。

还有一个不要求 \(\tau\ne0\) 的外区。
令 L 为[完整幅度](H-CONFINEMENT.md)，则存在绝对常数使每个联合非内点满足
\[
 \boxed{\ L\le C
       \max\left\{ \max_{i\in\{14,13,12,8,4,2\}}|S_i|^{1/(16-i)},
       \max_{i\in\{10,9,7,5,3\}} |R_i|^{1/(32-i)}\right\}.\ }         \tag{5}
\]
反之按 L 归一，若右端裸最大值可趋零，则有 \(L=1\)
的非内点列趋于仍是非内点的极限，右侧十一量全为零。
由 \(y=0\) 处的九个条件得所有奇 S 系数及 \(S_{10},S_6\) 都为零。
再用 (4)，只余 \(S_0,R_8,R_6\) 可非零，且至少一个非零。
[七槽页引理二](SEVEN-EXTERIOR.md)已给出这样的每一点都在 A 的全维内部，矛盾。

因此只要将 (5) 中的十一项限制在任意有界集，
其余十六项
\[
 S_{11},S_{10},S_9,S_7,S_6,S_5,S_3,S_1,S_0,\quad
             R_{15},R_{14},R_{13},R_{12},R_{11},R_8,R_6
\]
同时任意相对增长，可能缺口仍然一致有界。
这允许变动 \(\tau\) 并过零，与 A 图单独在 \(\tau\ne0\) 上的十三项定理
使用不同的冻结坐标。仍未排除有界开缺口。

## 3. 最高奇项的界

用[奇部四项页](ODD-FOUR.md)的 \(B=|y|>0\) 和 n。已有
\(h=O(Bn)\)。以 (2) 及 \(|R_{13}|=O(|\tau|^{3/5})\) 代入该页 (1') 得
\[
     n\lesssim\max\{1,B^{-1/9}, B^{-3/28}n^{1/28},
                                    B^{-17/160}n^{3/160}\}.
\]
故 \(n=O(B^{-1/9})\)，特别有 \(h=O(B^{8/9})\)。
继续取 \(L=1\) 后用各自权次还原，得到全局必要条件
\[
       |H|^9\le C B^8 L^{21},\qquad
       |A_j|^9\le C B^{9-j} L^{21j}\quad (1\le j\le6)
\]
其中 \(A_j=S_{13-2j}\)。两个不等式在 \(B=0\) 上由连续性延拓。

## 4. 不限符号的进一步加强

利用[二阶加权展开](B-QUARTIC-SECOND.md)，在第 1 节的相同 T 上有
\[
       |\tau|\lesssim\max\{h^{3/10}\sqrt\delta,\ |r|/T\},\qquad
                    \boxed{|\tau|\lesssim h^{5/17}.}                \tag{6}
\]
不需要对 \(H\mathfrak m\) 或 \(H r\) 作符号假设。

若第一式不成立，按第 1 节取联合闭包外的列，使
\[
       T\delta |w|^5=\frac{32|\tau|^5}{h^{3/2}\delta^{5/2}}\to\infty,
       \qquad |u|/|w|=|r|/(T|\tau|)\to0.
\]
w 有界，故 \(T\delta\to\infty\)，\(u\to0\)，
且极限的 \(p,m,w\) 不同时为零。
在 w 极限非零或 m 极限不超过 p 极限的平方除以八时，
用可变尺度第一层。剩下情况 w 趋零但不为零，m 有正下界。
于是二阶加权展开的全部条件成立，仍有实际 B 真逆，矛盾。

由 (2) 及 \(\delta=O(1)\)，(6) 第一式给
\[
        |\tau|\lesssim\max\{h^{3/10},T^{-5/4}\}.
\]
而 (1) 有 \(|\tau|\lesssim h^{5/9}T^{10/9}\)，
故 \(T\gtrsim|\tau|^{9/10}/\sqrt h\)。
若由 \(T^{-5/4}\) 控制，得
\(|\tau|^{17/8}\lesssim h^{5/8}\)，故两种情况均给出 (6)。
还原物理权后为 \(|\tau|^{17}\le C |H|^5 L^{264}\)，
包括 \(H=0\) 的情形。

**体积推论。** 任意固定紧集内 \(0<|H|\le\epsilon\) 部分，
联合非内点体积是 \(O(\epsilon^{364/85})\)。
在 \(0<|S_{13}|\le\epsilon\) 部分则为 \(O(\epsilon^{104/17})\)。
确实第一项按 H 积分，用 \(D_p,D_q,b_*,m_q,\mu\) 的长度指数
\(2/5,1/2,3/4,1/2,1/4\)。加上 H 本身，指数和为 \(17/5\)。
余式五项 \(\tau,R_{14},R_{13},R_{12},R_{11}\) 用 (6) 与四余式定理，
再加 \((5/17)(1+4/5+3/5+2/5+1/5)=15/17\)。
第二项按 \(B=|S_{13}|\) 积分，
用第 3 节其余六个奇 S 系数的指数 \(1-j/9\)，
加上 B 本身为 \(14/3\)。再加 \(D_q,\mu\) 的指数 \(4/9,2/9\)，
及五项余式的 \(40/51\)，即得所述界。
这里的换元同[三图联合页 §4](QUARTIC-FLAG.md)，各主元均为非零常数。
没有由体积估计推出开缺口不存在。

在本目录运行 `python -B b_quartic_variable.py` 和 `python -B b_quartic_second.py`。
其它依赖见[四次旗](QUARTIC-FLAG.md)、[四余式](TAIL-FOUR.md)及所引各页。
结论为经典证明与精确算术验证。
