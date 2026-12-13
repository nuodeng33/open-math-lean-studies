# J08　把 A 的整根轴一次消掉：十六个自由正规坐标的统一判据

## 1. 结论与坐标

首一中心化 \(Y=S^2+R\)，\(S\) 首一十六次、\(S_{15}=0,\ \deg R\le15\)。在 \(\tau=R_{15}>0\) 一侧记
\[
 x=R_{11}/\tau,\qquad y=R_{14}/\tau,\qquad z=R_{13}/\tau,\qquad
 b=(S_3,\ldots,S_{14},y,z).
\]
下面给出只用 \(b\) 的一元实代数检验；它能一次判断一整条 \(x\) 轴上的充分下界。

**一块已证的域。** 存在 \(\mathbf1\in\mathbb R^{14}\) 的实开邻域 \(U\)，使
\[
 b\in U,\quad \tau\in(0,\infty),\quad
 (S_0,S_1,S_2,R_0,\ldots,R_{12})\in\mathbb R^{16}                          \tag{1}
\]
的所有目标都在 A 类真实六乘法输出的完整目标空间欧氏闭包内。一般共同守卫上 \(I_A\ge2\)，因而至少四个有序正则实 A 原像。特别地，\(x\) 无界，两端都包括，不用假设 \(R_{12}\) 小。按第 4 节的两个切口区间，有些区域还能保证至少六个。

这不是十六个连续的普通低系数。\(Y_{19..30}\) 三角决定 \(S_{3..14}\)，\(S_{0..2}\) 可任取，等价于 \(Y_{16..18}\) 可任取；但 \(Y_{13..15}=(S^2)_{13..15}+\tau(z,y,1)\) 必须随之变化。普通槽 \(Y_0,\dots,Y_{12}\) 十三个可独立任取。取 \(Y(-X)\) 还得到 \(\tau<0\) 一侧的镜像域，不需改变乘法次数。

**与旧结果的边界。** 上游 [两张六次墙](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-high-norm.md) 已证明固定 \(b,\tau,x\) 时其余十五坐标不改变有序实根数模四；[有向式模四](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-index-audit.md) 可直接处理奇有向数。这里不仅不固定 \(x\)，还在**旧模四检验为零**的开域获得严格非零整数下界，包括 \(x=1\) 附近及两个无界尾段。不是说这些点之前已知无解，也不排斥旧的其它充分条件在部分区域适用。第 2 节判据为充分条件，未通过不说明有空纤维。

## 2. 适用于其它一般高标签的有限检验

采用 [J05 所列固定上游版本和有向式](../J05/README.md)，即 [全图式 (3)](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-quadratic-line-ends.md) 及 [G 组式 (1)](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-g-boundary.md)。以下在次数、零端、平方自由、互素性和判号所需的一般守卫有效时叙述，先处理 \(\tau>0\)。

**G 组。** 令 \(H=S_{13}S_{14}-4S_{11}/3,\ a=(S_{14}-p)/4,\ c=(S_{13}-H/p)/4,\ e=X^4+aX^2+cX\)。用 \(\operatorname{res}\) 表 \(X^{-1}\) 系数，定义
\[
\begin{split}
 B_6&=p^3\operatorname{res}(S/e^2),\qquad M=p^4\operatorname{res}(S/e),\\
 A_0&=p\big((a-S_{14})z+(c-S_{13})y+S_{14}^2-S_{12}-aS_{14}\big),\\
 D&=pB_6'-3B_6,\quad V=pB_6,\quad N=A_0 B_6+M,\quad W=N'V-NV'.
\end{split}
\]
因为 \(p\operatorname{res}(eR/S)=\tau(A_0+xp)\)，原九次式等于 \(\tau(N+xV)\)，且 \(K=-\tau p^3/B_6>0\) 恰为 \(V<0\)。令 \(\nu(x)\) 为 \(N+xV\) 在 \(V<0\) 的不同实根数。每根对 \(J_{\rm cut}\) 至多损失 2；至于 G 组后两行是否真正过筛不必假设。于是
\[
 J_{\rm cut}\ge-2\nu(x),\qquad
 J_*=-\operatorname{sgn}H\!\!\sum_{D=0,\,V<0}
                 \operatorname{sgn}\big(D'(N+xV)\big).
\]
这是因 \((B_6/p^3)'=D/p^4\)。一旦 \(\gcd(N,V)=1\) 且 \(\deg N=9>\deg V=7\)，\(\nu(x)\) 随有限 \(x\) 变化仅可能在 \(W(p)=0,\ V(p)<0,\ x=-N(p)/V(p)\) 处跳变。也可直接用每个 \(V<0\) 连通区间内 \(N/V\) 的单调段数上界 \(\nu\)。

**小次数项。** 用 [五、六次页](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-zero-pencil.md) 及 `a_index_zero.py` 的清分母约定。以 \(u\) 表两组各自的自变量，按 `build` 前四行顺序，归一后记为
\[
 n_x=n+xT,\quad m,\qquad F,\quad g+xL .
\]
这里 \(n\) 不是 \(B_6\) 的实根数，后者另记为 \(n_B\)。在前两行把原自变量换为 \(\tau u\)，行分别乘正尺度 \(\tau^5,\tau^7\)；后两行不换元，行均乘正尺度 \(\tau\)。因此只用 \(b,x\)；脚本对未特化行检查齐次性、全体未使用的坐标及 \(x\) 的次数。原符号为
\[
 J_5=-\!\sum_{n_x(u)=0}\operatorname{sgn}(u\,n_x'(u)m(u)),\qquad
 J_6=\!\sum_{F(u)=0}\operatorname{sgn}(u F'(u)(g(u)+xL(u))).
\]
改写第一项可避免隔离随 \(x\) 移动的五次实根。因 \(u m\, n_x\) 的次数为 \(1+6+5=12\)，两端同号，各单实根的过零方向之和为零。故
\[
                  J_5=\sum_{u m(u)=0}\operatorname{sgn}\big((u m)' n_x\big).      \tag{2}
\]
包括 \(u=0\) 的项。两项至此只剩**固定实根上的仿射判号**，不会把一个五次根碰撞误作有向跳变。

**九次项。** 对上游根式的 \(f=h_9\)，展开前三个最高系数得到
\[
 f_9=-715/65536,\qquad f_8=-429y/4096,\qquad
 f_7=(429S_{14}-462z-1386y^2)/4096.
\]
这是由 \(\sqrt{1-wv+(S_{14}-wy)v^2+(S_{13}-wz)v^3+\cdots}\) 的九阶项直接取出。\(f(0)\) 只需 \(S_{7..14}\)。用头三项符号变差加七为 Descartes 上界，再按 \(f(0)\) 与负首项确定的奇偶性向下取相应最大非负整数 \(m_0\)。于是 \(Z_9\ge-m_0\)，且 \(Z_9\equiv m_0\pmod2\) 于一般位置成立。

**合并。** 对每个一般 \(x\) 定义
\[
 \mathcal L(x)=
 \frac{25-\operatorname{sgn}y+2a_s-L_{51}-n_B+2\chi+J_5(x)+J_6(x)}2
      +J_*(x)-2\nu(x)-m_0,                                                 \tag{3}
\]
其中 \(a_s=-\operatorname{sgn} f(0)\)。则 \(I_A\ge\mathcal L(x)\)，并且二者模二同余。把 \(V<0\) 上 \(W,D\) 给出的水平值、(2) 和 \(J_6\) 的固定根仿射零点合并排序。开胞腔上 (3) 恒定，选择各胞腔代表点作 Sturm–Tarski 判号即可，不必枚举低槽。若全部下界为正且这些判号条件在高标签开域内稳定，就得到整个开域乘以所有自由坐标的闭包结论。重合或退化切口不能无条件宣称对高标签稳定；下例用固定严格区间分离。

## 3. 全一中心的整轴证书

在 \(b=\mathbf1\) 上，
\(H=-1/3,\ A_0=1/12-7p/4,\ f(0)=7/32\)，前三首项为
\(-715/65536,-429/4096,-1419/4096\)，故 \(a_s=-1,\ m_0=7\)。
记 \(\mathrm{TaQ}(Q,P)\) 为 \(P\) 的不同实根上 \(\operatorname{sgn}Q\) 的和。纸面可按脚本的负余式链复核
\[
\begin{array}{c|c|c|c}
 P & \deg P & \mathrm{TaQ}(1,P)& \text{另一项}\\\hline
 B_6&6&2&\mathrm{TaQ}(p,B_6)=2\\
 D&6&2&\mathrm{TaQ}(V,D)=2\\
 W&15&3&\mathrm{TaQ}(V,W)=3 .
\end{array}
\]
\(B_6\) 首尾均负，故 \(V<0\) 只有两段：若 \(b_1<b_2\) 为两个正根，恰为 \((0,b_1),(b_2,\infty)\)。两段内都没有 \(D,W\) 根。因此 \(J_*=0,\ \nu(x)\le2,\ J_{\rm cut}\ge-4\) 对整轴有效。这里没有对无界 \(x\) 作有限网格外推。

\(L_{51}\) 由 51 次范数的实 Cauchy 指数算得 **−5**；二元结式有理隔离复核为 \((3,2,-1,-5)\)。大尺度二次式 \(-37u^2-48\) 无实根，故 \(\chi=0\)。本例前四个清分母行及 \(x\) 斜率是
\[
\begin{split}
 n&=125-390u-480u^2-238u^3-78u^4-12u^5,\qquad T=12u(2u+5)^2,\\
 m&=625+1500u+1680u^2-9280u^3-12180u^4-5016u^5-680u^6,\\
 F&=-100/27-(155/9)u^2-(70/3)u^4+40u^5+25u^6,\qquad L=-(512/3)u^5,\\
 g&=-(100/27)u-(20/3)u^2-(155/9)u^3-(575/9)u^4\\
  &\hspace{14mm}+(1082/3)u^5+(170/3)u^6+(35/3)u^7+5u^8 .
\end{split}
\]

## 4. 四个切口和量词

分别对 \((P,A,C)=(m,n,T),(F,g,L)\)，各有两个简单实根。令 \(\sigma=uP'C\)。脚本检验 \(\mathrm{TaQ}(1,P)=2,\ \mathrm{TaQ}(\sigma,P)=0\)，且无零符号。以 \(s=\pm1\) 选择唯一 \(\operatorname{sgn}\sigma=s\) 的根；在该根的切口 \(\gamma=-A/C\) 上，判号贡献为 \(s\operatorname{sgn}(x-\gamma)\)。两组中正、负斜率的切口依次记作 \(\alpha_-,\alpha_+\) 与 \(\beta_-,\beta_+\)。用
\[
 \operatorname{sgn}(t-\gamma)
 =\tfrac12\left(\mathrm{TaQ}(Q,P)+s\,\mathrm{TaQ}(\sigma Q,P)\right),\quad
 Q=C(A+tC)
\]
在有理端点验得
\[
 -3<\alpha_-<-2,\qquad 0<\alpha_+<1,\qquad
 1<\beta_-<5/3,\qquad 5/3<\beta_+<2.
\]
由 \(T(0)=0,\ m(0)n(0)>0\)，(2) 的零根贡献正一。于是
\[
 J_5=1+2\mathbf1_{(\alpha_-,\alpha_+)},\qquad
 J_6=2\mathbf1_{(\beta_-,\beta_+)},
\]
在切口外成立。记两区间指示函数之和为 \(\epsilon(x)\)。代入原式，得
\[
 I_A=13+\epsilon(x)+J_{\rm cut}+Z_9\ \ge\ 2+\epsilon(x),\qquad
 I_A\equiv\epsilon(x)\pmod2 .
\]
所以两个有界切口区间内至少六个有序正则实原像；其余开区间至少四个，尽管旧模四检验在后者不给非零性。以上均只在共同一般位置计数。

上述所有带根的固定多项式在中心保一般次数、简单且判号互素。\(T(0)=0\) 是未特化恒等式。四个切口的严格分离及固定符号和由此同时在一个 \(U\) 内保持。\(x,\tau\) 的无界性已经分别由整轴单调与正齐次缩放处理。对切口、重根、读出失效等特殊目标，在 (1) 这个开集里以共同一般位置逼近，必要时改变高标签，得完整目标空间闭包结论；不推出每个特殊目标有真原像。

## 5. 复现

Python 3.11+，`python-flint==0.9.0`，断言开启。默认离线重跑有理系数、负余式链、两条单调区及四切口。跨核另需 SymPy 和 J05 固定提交 `ebd7f53001554bc0566b20fc881f3adabeaf2797` 的 `MultiplicationBudget/degree32` 目录 `D`：

```sh
python3 -B verify-j08-a-cylinder.py
PYTHONPATH="$D/synthesis:$D/a_exchange/boundary_chart:$PYTHONPATH" python3 -B verify-j08-a-cylinder.py --cross
```

跨核查未特化依赖和齐次权，分别在 \(x=0,1\) 还原全部仿射行；原 `intervals` 在 51 次槽固定填了旧例的 \(+5\)，本例必须以实际的 `ray.signed` 得到 \(-5\) 后才比对。参考 \(x=1\) 其余自由坐标为零的形式结果 \(I_A=12\)，不代替一般位置证明。上游定理、实开性及闭包推理是计算机辅助经典证明，不是端到端 Lean。
