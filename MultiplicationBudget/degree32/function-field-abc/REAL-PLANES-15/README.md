# 退化 A 图上的整平面与开邻域

这里证明 [J44BP 工作记录](../J44BP/PROOF-LEDGER.md) 中的两个待核实命题。采用 [J44AE §2](../J44AE/README.md) 的原 A 图和 [J44BO §4](../J44BO/README.md) 的中心。相邻形式根系数的定义来自 [上游 a-index-lines](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-index-lines.md)。以下论证不使用有向实根数、逃逸穷尽或临界壁分类。

**与已有结论的重叠。** 固定上游 [a-wall-ratio §1](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-wall-ratio.md) 已有 \(\tau\ne0\) 时不加 Hankel 条件的闭包平面（还包括斜面），[a-real-strip §1](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-real-strip.md) 已有三个 Hankel 行列式非零时、任意五三次槽的内点和统一宽度。上游 \(w=\tau\alpha\)，其 \(d_i=j m_{i-1}\)（§4 的 \(m_i\)），因为 \(M-S\) 是常数且仅用到 \(1\le i\le5\)。所以 §1–5 中一般平面、一般竖带的结论已有，本文给出另一套角参数与证明。上游的三个非零条件甚至足以免去本文 (3) 的附加四方向要求。本文的增量在 **§6**，按一般 \(\Xi\) 一次处理全部 j、包括 Hankel 退化层的换主元和三次角式，以及 [带标射线交数](RIDGES.md)。

另有[全局纤维维数界](FIBERS.md)。它用三图共同的射影检验排除未列出的余维二收缩，直接限制 [RIDGES](RIDGES.md) 所需的二维扫线来源。

## 1　陈述

记 \(E=\langle1,X,X^2,X^4\rangle\)。取首一三十二次、无三十一次的实目标 \(Y=S^2+R\)，其中 S 首一十六次，\(\deg R\le15\)。令
\[
 H=(Y_{30},\ldots,Y_7),\quad \Xi=(Y_{30},\ldots,Y_9,Y_7),\quad
 h_i(\alpha)=[v^i]\sqrt{v^{16}\big(S(1/v)-\alpha R(1/v)\big)},\quad \tau=R_{15}.
\]
取首项 1 的形式根。\(\mathcal A\) 是三图中的 A 在去 E 的二十七维目标空间里的实像闭包。

* 若 \(\alpha>0,\ h_9=h_{10}=0\)，则**任意 \(Y_5,Y_3\)** 的目标都在 \(\mathcal A\) 中。
* 对 Zariski 一般的 \(H\)，每个正根 \(h_9(\alpha)=0\) 都给出唯一使 \(h_{10}(\alpha)=0\) 的 \(Y_6\)，相应**整张平面都在 \(\operatorname{int}\mathcal A\)**。等价的一般性可以放在中心参数 \((\Xi,j),\ j=\alpha^{-1/2}>0\) 上。因而 [BO (11)](../J44BO/README.md) 对一般 \((\Xi,r)\) 的 \(\mu=0\) 整条竖线都在内部，且还允许只改 \(Y_5\) 任意量。
* 若另用[上游 a-exterior](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-exterior.md)，则在前项的每个一般中心，可在 \((H,Y_6)\) 中取正半径邻域，**同一邻域**对任意 \(Y_5,Y_3\) 都成立。可对满足下文开条件的紧中心族统一取半径。

结论允许闭包，未声称平面每个特殊点都有有限原逆。这里始终先作全空间闭包，内点也指全空间内点。

## 2　中心与解析参数

用 \(M\) 表示首一十六次、无十五次的多项式，\(N=\sum_{i=0}^8 n_iX^i,\ n_8=j,\ n_7=h\)。中心为
\[
                     Y^0=M^2-N^2\bmod E .
\]
若 \(j\ne0\)，则 \(S=M-j^2/2,\ \tau=-2jh\)。反过来，取 \(\alpha=1/j^2\)，令
\[
 M=S+j^2/2,\qquad N=j\sum_{i=0}^8 h_i(\alpha)X^{8-i}.
\]
由 \(M^2-Y=j^2(S-\alpha R)+j^4/4\) 可知 \(H\) 与中心一致恰当 \(h_9=0\)，再要求六次一致恰当 \(h_{10}=0\)。后式中 \(Y_6\) 的系数为 \(-\alpha/2\)。改动五、三次不影响这两式。给定 \((\Xi,j)\) 且 \(\tau j\ne0\)，由 15 到 9 次三角恢复 \(h,\ldots,n_1\)，由七次以主元 \(-2h\) 恢复 \(n_0\)。这唯一给出中心，其八次槽即唯一满足 \(h_9=0\) 的值（对 \(Y_8\) 的斜率为 \(-\tau\alpha^2/4\)）。BO 的 \(\lambda N\) 由移动 \(n_0\) 吸收。

下面先取 \(jh\ne0\)，把 \(\theta=(M,N)\) 的 24 个系数当作**自由**变量。令 \(x=M_{14}, y=M_{13}, z=M_{11}\)，并设
\[
\begin{aligned}
 d&=x-a,\quad f=y-b,\quad g=z-af-bd,\quad q=h/g,\quad m=M_{12}-ad,\\
 H_6&=M_{10}-bf-dm,\quad H_5=M_9-ag-fm,\quad H_3=M_7-gm-aH_5-bH_6,\\
 (A_*,B_*,C_*)&=(x-2a,y-2b,z-2ay-2bx+6ab),\\
 (u,w,s)&=(n_6,n_5,n_3)-q(H_6,H_5,H_3)-j(A_*,B_*,C_*),\\
 D&=s-(y-3b)u-(x-3a)w,\quad A=A_*+D/(2w),\quad B=B_*+D/(2u),\\
 \chi&=g-Af-Bd+2AB,\qquad \widehat N=N+q(X^{12}+dX^{10}+fX^9).
\end{aligned}
\]
取独立读出 \(\mu\)，则
\[
 \mathcal F=M^2-\widehat N^2+\mu(X^8+AX^6+BX^5+\chi X^3)\bmod E                     \tag{1}
\]
在 \(guw\ne0\) 上落在 \(\mathcal A\)。确实若 \(D\ne0\)，取 \(V=2uw/D,\ \nu=(j-V)/q\)，有 \((u,w,s)=V(A-A_*,B-B_*,\chi-C_*)\)。令
\[
 T=X^{12}+dX^{10}+fX^9+gX^7+\sum_{i=6,5,3}t_i X^i,\qquad
 (t_6,t_5,t_3)=(H_6,H_5,H_3)-\nu(A-A_*,B-B_*,\chi-C_*).
\]
写 \(D_0=X^8+AX^6+BX^5+\chi X^3,\ e=X^4+aX^2+bX\)。直接有
\(M-(T+\nu D_0)e-(m-\nu)T\in\langle1,X,\dots,X^6,X^8\rangle,\ \widehat N-qT-jD_0\in E\)。半差常数吸收进 \(T,D_0,E\) 的独立读出。原门稠密开集的恢复也可直接看出。第三门用
\((X^4+cX^2+lX)(X^4+(A-c)X^2+(B-l)X)\)，取 \(A-2c\ne0,\ l=(\chi-cB)/(A-2c)\)，模 E 得 \(D_0\)。第四门取
\((D_0+U)L,\ L=X^4+(d-A)X^2+(f-B)X\)，第五门取 \((T+\nu D_0+U')e\)。
\(U,U'\in\langle X^4,X^2,X\rangle\) 分别配准模 \(E+\langle D_0\rangle\) 的 6、5、3 三槽。对任一乘子 \(X^4+kX^2+lX\)，三阶系数矩阵的列为 \((k-A,l-B,-\chi),(1,0,l),(0,1,k)\)，行列式 \(Al+Bk-2kl-\chi\)，在原自由均值图上均非恒零；故其像全在真门闭包。原第六门用均值加减半差相乘即可。\(D=0\) 由连续性加入，例如改 \(n_3\) 就能避开。

## 3　两个尺度

取 \(a=1/t,\ b=\beta/t^e\)，这里用 e 为指数。下表中 \(\beta\) 随 \(\theta\) 和自由参数 \(p\) 或 \(c\) 解析变化。置 \(U=u/a,\ V=w/b,\ T'=s/(ab),\ \bar A=A/a,\ \bar B=B/b,\ W=\chi/(ab)\)。表中列的是 \(t=0\) 的值。

| 量 | \(e=1,\ \beta=h/(2jp)\) | \(e=2,\ \beta=2jc/h\) |
|---|---|---|
| \(U/j,V/j,T'/j\) | \(2-p,\,2+p,\,2p-6\) | \(2-c,\,2,\,c-6\) |
| \(\bar A\) | \(-(1+p)/(2+p)\) | \(-(1+c)/2\) |
| \(\bar B\) | \((3p-1)/(2-p)\) | \((c-1)/(2-c)\) |
| \(W\) | \(2(2p^2-3)/(p^2-4)\) | \((c^2+3c-6)/(2(c-2))\) |
| \((qf/t,qd/t,q/t)\) | \((-h/2,-pj,0)\) | \((-h/2,0,0)\) |

只在 \(\beta U V\ne0\) 的有限参数处使用。各量解析，因 \(g/(ab)\to2\)，\(q=O(t^{e+1})\)；代入 \(H_6,H_5,H_3\) 后，分别除以 \(a^2b,ab^2,a^2b^2\) 不留负幂。再用 \(D/(ab)\to T'+3(U+V)\) 和 \(W\to 2+\bar A+\bar B+2\bar A\bar B\) 即得表中值。

先用第二列尺度 \(e=2\)。记 \(F(c)=c^2+3c-6\)，取任一根 \(c_i\)，非零且异于 1、2。将 \(W=t\kappa\) 以简单根解出 c。取 \(\mu=t^2 m\)，则 (1) 正则，\(t=0\) 给
\[
        Y^0 + m\beta\,(\bar B X^5+\kappa X^3).                               \tag{2}
\]
因此任何五次非零增量配任意三次都在闭包。由闭性加入五次零增量，并由扰动 \(\theta\) 加入 \(h=0\)。这证明第一项，**不需**一般性。

## 4　中心微分与明确的一般性

写 \(m_i=\operatorname{res}(X^iM/N)\)，res 表示 \(X^{-1}\) 系数。令
\[
 L=\begin{pmatrix}j&0\\ h&j\end{pmatrix},\qquad
 P=2L\left(\begin{pmatrix}m_2&m_3\\m_3&m_4\end{pmatrix}
     -\frac1{m_0}\binom{m_1}{m_2}(m_1,m_2)\right)L^{\mathsf T}.
\]
取 \(m_0\ne0\)，则 \(\theta\mapsto H(Y^0)\) 局部解析可逆。临时给 N 添加 \(z_9X^9+z_{10}X^{10}\) 后，在保持 H 不动时，六、五次对 \(z_9,z_{10}\) 的微分恰为 P。

确实 \(M\dot M-N\dot N\) 次数至多 6，故 \(\dot M=\gamma_0+\gamma_1 X+\gamma_2 X^2,\ \dot N=[M\dot M/N]_+\)。比较最高两项得 \((\gamma_1,\gamma_2)^t=L^{\mathsf T}(\dot z_9,\dot z_{10})^t\)，余式第七项消失即 \(m_0\gamma_0+m_1\gamma_1+m_2\gamma_2=0\)。故 \(\dot z=0\) 时只有零解。余式第六、五项依次由 \(L\) 乘 \(\operatorname{res}(X^i M\dot M/N),\ i=1,2\) 得出，再乘 2 即为 P。

在以下一般性下工作。令 \(p_\pm=\pm\sqrt{3/2}\)，取 \(e=1\) 对应 \(\beta,\bar A,\bar B\) 的表值，置
\[
 U_\pm=P\binom{-h/2}{-p_\pm j},\qquad
 V_\pm=\binom{\bar A}{\beta\bar B}\bigg|_{p=p_\pm}.
\]
要求
\[
           jh m_0\det P\cdot P_{11}\ne0,\quad
                [U_+],[V_+],[U_-],[V_-]\ \text{两两不同}.                    \tag{3}
\]
这些都是真开条件。对固定的 N，改变 \(M_7,\ldots,M_3\) 能三角任取 \(m_0,\ldots,m_4\)，主元 \(1/j\)。故 \(m_0\ne0\) 后可任取对称 P。\(V_\pm\) 的斜率分别为 \(-5h/(2jp_\pm)\)，两者不同；可逆 P 使 \(U_\pm\) 两向不同，且一般对称 P 可同时避开其余四个重合，因为对任何非零向量 v，对称矩阵作用在 v 上可取任一向量。四个方向的约束皆可用非零二阶行列式表达。故删去的中心集维数至多 23，投到 24 维 H 或 \((\Xi,j)\) 后仍如此。到 BO 的 \((\Xi,r)\) 用上述两条斜率及 \(h=-\tau/(2j)\) 即可。

## 5　一般整平面的内部性

在一个中心附近以 H 取代 \(\theta\)，先对解析延拓后的 **(1) 的实际 H** 求解。在以下三图上，\(t=0\) 时 \(H=H(Y^0)\)，故总能先做这步。记 \(\Delta_i\) 为输出第 i 项减去随实际 H 局部解析变化的中心第 i 项。令
\[
           (v_6,v_5)^t=P(-h/2,0)^t,\qquad v_6\ne0 .
\]
因为三图上 \(\mu=O(t^2)\) 且读出只有第八项进入 H，所以表中 \(qf,qd,q\) 的一阶项和 §4 恰给无读出部分的低槽导数。所有展开在其它局部变量上一致且解析。

### 5.1　\(\Delta_5\ne0\)

在 (2) 的图上用 \((m,\kappa)\) 解 \((\Delta_5,\Delta_3)\)，主元非零。在固定这两项和 H 下，
\[
                 \partial_t\Delta_6|_0
       =v_6+\frac{\bar A}{\beta\bar B}\bigg|_{c=c_i}\Delta_5 .
\]
两根所得乘数不同，因 \(2j\bar A/(h\beta\bar B)\) 的两个值为 \(-1/2\pm\sqrt{33}/6\)。至少一个图给非零导数，逆函数定理给内点。

### 5.2　\(\Delta_5=0,\ \Delta_3=z_0\ne0\)

仍取 \(e=2\)，这次置
\[
                 t=k F(c),\qquad \mu=t^2 k m .
\]
这里 \(F(c)=c^2+3c-6\)，与 (1) 的映射 \(\mathcal F\) 无关。\(\Delta_3\) 中的读出为 \(m\beta W(t,c)/F(c)\)，在 \(F(c)=0\) 也解析，因为
\[
 W(t,c)=\frac{F(c)}{2(c-2)}+t\widetilde W(t,c).
\]
故 \(k=0\) 时 \(\Delta_3=m\beta/(2(c-2))\)，用其解出 m。包括 \(k=0\) 或 \(F(c)=0\) 时，解析映射的值都由稠密的 \(k F(c)\ne0\) 加入闭包。在固定 H 和 \(\Delta_3=z\) 时，
\[
 \binom{\Delta_6}{\Delta_5}
     =k\left\{\binom{v_6 F(c)}{v_5 F(c)+2z(1-c)}+O(k)\right\}.                \tag{4}
\]
在 \(z=z_0\) 时括号的常项从不为零。它在射影直线上的方向是可逆射影变换作用于 \([F(c):2(1-c)]\) 的结果。该方向遍历整个实射影直线，且对每个方向能取有限 \(c\ne0,2\) 使微分非零。确实有限斜率 \(\lambda\) 给出
\[
         \lambda F(c)-2(1-c)=0,\qquad \operatorname{disc}=33\lambda^2+20\lambda+4>0 .
\]
零斜率取 1，无穷取 \(c_i\)。经过排除值 0 或 2 时，另一根相应为 3 或 \(-1\)。这里用到在 \(D=0\) 上的闭包延拓。

因此 (4) 给整个邻域。准确地说，若 \(\Delta=(\Delta_6,\Delta_5)\ne0\) 的遗漏目标趋于该点，取子列使 \(\Delta/\|\Delta\|\) 趋于单位向量 d。令 \(k=\|\Delta\|\,s\)，对 (4) 除以 \(\|\Delta\|\) 得解析延拓。在零半径时，解 \(s V(c)=d\)，V 是括号常项，允许 s 带号。方向微分非零保证 \((s,c)\) 的两列独立，故对移动的 H、z、单位方向、半径也能解，矛盾。若 \(\Delta=0\)，直接用 §3。

### 5.3　\(\Delta_5=\Delta_3=0\)

取 \(e=1,\ \mu=t^2m\)，则
\[
 \Delta_3=m\beta W(0,p)+O(t),\quad
 \Delta=t\left\{P\binom{-h/2}{-pj}+m\binom{\bar A(0,p)}{\beta\bar B(0,p)}+O(t)\right\}.
\]
给定任何单位极限方向 d，由 (3)，可取一个符号，使 \([d]\) 既不等于 \([U_\pm]\) 也不等于 \([V_\pm]\)。在 \(p=p_\pm\) 取唯一的非零 s、m 使 \(s(U_\pm+mV_\pm)=d\)。令 \(t=\|\Delta\|s\)，照上节对最后两式除以半径。零半径下首式取 \(\Delta_3=0\)，对 p 主元 \(m\beta W_p(0,p_\pm)\ne0\)，对 s、m 导数均零。后两式对 s、m 可逆。故逆函数定理排除所有趋近该点的遗漏序列。特别，这允许 \(\Delta_3\) 以任意快慢趋零。用 \(e=2\) 的角式直接令 \(z_0=0\) 会丢失此结论。

最后，对满足外区定理高部非零条件的紧中心族，在 \(\Xi\) 的稍大紧邻域上取统一外区界。只需保护界内 \(Y_5,Y_3\) 的紧盒，前述全空间内点性和紧性给统一半径。

## 6　同时控制一条冻结上的所有中心

**加强结论。** 可以只删去 23 维 \(\Xi\) 中的真代数闭集。在余下的每个冻结上，取**所有** \(j>0\) 的中心平面的并
\[
 \mathcal P_\Xi=\left\{\big(Y^0_8(j),Y^0_6(j),y_5,y_3\big):
              j>0,\quad y_5,y_3\in\mathbb R\right\}.
\]
它与 \(\partial\mathcal A\) 的交集至多是**有限个点**。这比先删去有限个 j 强，因为一个例外 j 原本留下完整二维平面。若联合实像真有共同开缺口，那么在这个冻结上，开缺口的闭包与 \(\mathcal P_\Xi\) 也至多交在同一有限集。

由 §2，\(jh\ne0\) 上的中心空间与 \((\Xi,j)\) 有理同构。因此只要删去中心空间中余维至少二的例外，投到 \(\Xi\) 后都能一次避开。同时，任一真代数坏集在一般 \(\Xi\) 上只剩有限个 j。以下都按这个规则。以 \(m_0,\ldots,m_4\) 的独立性及 P 的任意性，分列仅有的困难。

### 6.1　\(m_0\ne0\) 时，五次零位移上的三次角方程

§5.1 不用 \(P_{11}\ne0\)，因为 \(\Delta_5\ne0\) 时两个导数总有一个非零。§5.2 只需 \(P_{11}\ne0\)，不需 \(\det P\ne0\) 或四线条件。§5.3 失效的 j 仅有限，所以在这些 j 上均可先留一个中心点 \(\Delta_5=\Delta_3=0\) 不判。只剩有限个 \(P_{11}=0\) 的 j，其上还要处理 \(\Delta_5=0,\ \Delta_3=z_0\ne0\)。可令 \(P_{12}P_{22}\ne0\)，同时消失已是余维二。

写
\[
     \delta=h/(2j),\quad d_0=P_{22}/(\delta P_{12}),\quad
     C=z_0/(2j\delta P_{12}),\qquad F_1(p)=2p^2-3.
\]
使用 \(e=1\)，有限 \(p\ne0\) 时置
\[
                      t=k F_1(p),\qquad \mu=t k m U V .
\]
这次允许 \(p=\pm2\)。确实 \(U V\bar A,U V\bar B,U V W\) 由定义为解析函数，\(U V W|_{t=0}=-2j^2 F_1(p)\)，所以 \(U V W/F_1(p)\) 在代入后也解析。所得值都用 (1) 在稠密开部的连续延拓。先解 H、\(\Delta_3=z\)，后者在 \(k=0\) 时等于 \(-2j^2\beta m\)。在 \(z=z_0\) 时，\(\big(\Delta_6,\Delta_5/\delta\big)/k\) 在零面的值是 \(-j P_{12}\) 乘
\[
 \begin{split}
 X(p)&=p\left(F_1(p)+C(p+1)(p-2)\right),\\
 Z(p)&=(1+d_0p) F_1(p)+C(3p-1)(p+2).                                 \tag{5}
 \end{split}
\]

在 \(p=\infty\) 也有此方向。用 \(s=1/p,\ a=1/(ks),\ b=\delta/k,\ \mu=k^2 s m\)。直接有 \(g/(ab)\to2\)、\(sU,sV,sT'\) 在 \(k=s=0\) 正则，值为 \(-j,j,2j\)。例如 \(q=k^2s\) 乘单位，代入 \(s qH_6/a,s qH_5/b,s qH_3/(ab)\) 的每项都无负幂。故 \(\bar A,\bar B,W\) 正则，\(W\to4\)。三次读出为 \(\delta m W\)，仍可解。零面二向量等于 \(-jP_{12}\) 乘 \(s^3(X(1/s),Z(1/s))/(2-3s^2)\)，可由 \(s\ne0\) 时两套一阶参数的换算或直接代入得到。

两式作三次齐次化以后，除去有限个 C，不存在实公共零点。无穷点因 \(d_0\ne0\) 已排除，零点 p=0 只需删 \(C=-3/2\)。其余公共根必满足
\[
       d_0(p+1)(p-2)-2(p+3)=0,\qquad C=-F_1(p)/((p+1)(p-2)).
\]
确实 \(p=-1,2\) 时 X 非零，\(F_1(p)=0\) 时 \(C\ne0\) 也使 X 非零。至多再删两个 C。

对每个所需方向，和 (5) 取行列式得到实齐次三次式。非竖方向一定有非零 p 或无穷远的**奇重**实根，因 \(p=0\) 给竖方向，实奇次式必有奇重实根。竖方向取 X 括号的根，其判别式 \(9C^2+28C+24>0\)，降次时仍有非零简单根。奇重即够用。按 §5.2 归一半径，先在方向的一个非零坐标上解带号半径参数，另一坐标的剩余恰是行列式除以非零因子。选近旁两个异号端点，移动目标后仍异号，介值定理完成真正的邻域覆盖。这就在每个 \(P_{11}=0\) 的 j 只留至多三个额外点。

### 6.2　\(m_0=0\) 时换高部主元

在此层可取 \(m_1\ne0\)。把实际 \(H\) 改为 \(H'=(\Xi,Y_6)\)，现在用 \(\Delta=(\Delta_8,\Delta_5)\)，其余增量也按 \(H'\) 所定的中心计。写 \(K=M\dot M-N\dot N\)，仍用 §4 的 \(z_9,z_{10},\gamma_i\)。允许另有读出微分 \(r_6,r_5\)，在第八槽无一阶变化。设
\[
 l=K_8,\qquad \rho_i=\sum_{j'=0}^2\gamma_{j'}m_{i+j'} .
\]
则固定 \(H'\) 的条件是
\[
 \begin{aligned}
  &\deg K\le8,\qquad K_7=j\rho_0+l h/j=0,\qquad
     K_6=j\rho_1+h\rho_0+l n_6/j=-r_6/2,\\
  &K_5=j\rho_2+h\rho_1+n_6\rho_0+l n_5/j .
 \end{aligned}
\]
因为 \(\dot N=[M\dot M/N]_+-l/j\)，最高两项的公式不变，余式只多出 \(lN/j\)。在 \(m_0=0\) 时 \(\rho_0\) 已知，因此依次解 \(l,\gamma_0\)，主元 \(h/j,jm_1\)。这也证明了换元 \(H'\) 的局部可逆性。所得二向量微分
\[
     (2l,\,2K_5+r_5) = P'(\dot z_9,\dot z_{10})^t+(0,r_5-\kappa r_6),
          \qquad \kappa=h/j+m_2/m_1                                      \tag{6}
\]
用此式定义矩阵 \(P'\)，且 \(P'(-h/2,0)^t\) 第一项为 \(j^3m_1\ne0\)。

在 §5.1 的解法中，\(t=0\) 仍不改变 \(H'\)，固定 \(H'\) 后 (2) 不变。六次的一阶读出对八次没有影响，故 \(t\) 主元为 \(j^3m_1\)，任一根都有效。§5.2 中六次读出为二阶，(4) 原样成立，只将 \(v_6,v_5\) 改为 \(P'(-h/2,0)^t\)。这样每个 \(m_0=0\) 的 j 也至多留一个中心点。注意 \(H'\) 一般不能用于 \(\Delta_6\ne0\) 的平移，这里只沿着原来五、三次平面证明内部性。

综上，\(\Xi\) 一般时，令 \(B_\Xi\) 为 (3) 失效的有限正 j 集。上面的边界交点数至多
\[
                  |B_\Xi|+3\,\#\{j>0:m_0\ne0,\ P_{11}=0\}.
\]
该式对整个 \(\mathcal P_\Xi\) 使用一次，不按缺口数乘倍数。若一靶有多个中心还可逐个应用内点保护。

## 7　复验与限制

从本目录运行

~~~sh
python -B verify-angles.py
python -B ../J44BP/verify-plane.py --cross
~~~

前者需 SymPy，核验 §6 的无穷角正则性、三次角式、公根上界和两种主元的导数。后者是已有的 J44BP 工作脚本，需 SymPy 与 python-flint，核验 §3 的代数表、角判别式和斜率，并用有理算例交叉检查原门与固定 H 的微分。一般性、内点覆盖和闭包量词使用上面的经典推导。两份脚本都不检验 MF-25 全局结论。

[缺口边界的带标直线](RIDGES.md) 使用本页内点性和 BO 的水平极限分类。上述平面本身无法填入不与它们相交的候选缺口。尚未判定 \(d(6)\)。
