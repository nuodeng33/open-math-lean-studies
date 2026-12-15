# MF-25　放开常数项后的五维外区

本篇把 A 的有界余区从四维增至五维，同时保留每个原像的一张仿射平面。
新增的自由参数是**十六次形式平方根**的常数项。改变它时，原目标的十六次及
更低槽会一起变动。用 [J44AE §2](../J44AE/README.md) 的 A 图，始终先取
完整实目标空间中的欧氏闭包 $\mathcal A$，再作截面。

## 1　定理

令 $Y=S^2+R$，$S=[\sqrt Y]_+$ 取首一多项式部，
$S_{16}=1,\ S_{15}=0,\ \deg R\le15$，略去 $R$ 在 $E=\langle1,X,X^2,X^4\rangle$
的四个读出。记
$$
 x=S_{14},\quad y=S_{13},\quad z=S_{11},\quad j=z-3xy/4,\quad
 A_9=-2[v^9]\sqrt{v^{16}S(1/v)},\quad \tau=R_{15}.
$$
把 22 个量
$$
               \Xi'=(S_{14},\ldots,S_1,R_{15},\ldots,R_9,R_7)
$$
限制在满足 $y j A_9\tau\ne0$ 的任意紧集。则存在统一常数 $C$，使
$$
       \max(|S_0|,|R_8|,|R_6|,|R_5|,|R_3|)>C
                       \quad\Longrightarrow\quad Y\in\mathcal A .             \tag{1}
$$
因此对每个这样的冻结，五维补集有界，补集非空就有非空的有界开分支。
可将冻结紧集稍加厚，故远处其实是全目标闭包的内点。

[原四维外区](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-exterior.md) 固定 $S_0$ 或将其放在紧集内。
本次直接复用其中三个实隐函数图和 [J49 §§2–5](../J49/README.md)
的 7 比 9 权全角度结论。后者只取 A 引理，未用 C 的补偿。
[J15](../J15/README.md) 的 A 第十六轴用于最后一种情形。
这里没有从原来逐个 $S_0$ 的结论推断统一半径。

## 2　平移式以及同一个二次型上的两条直线

取原图均值 $M$，半差 $N=qT+\cdots$，$K=q^2$，
四次因子 $X^4+aX^2+bX$，方向
$D=(1,A,B,\chi)$。
由 [BO §3](../J44BO/README.md) 或 [均值公式](../DOUBLE-WALL-15/README.md)，
$M-S$ 最高八次、缺七次，令
$$
 A_*=x-2a,\quad B_*=y-2b,\quad
 D_*=(1,A_*,B_*,z-2ay-2bx+6ab).
$$
则 $2(M-S)$ 在四低槽上等于 $K D_*$。记 $s=S_0$，
$L=(R_8,R_6,R_5,R_3)$。给 M 加实常数 $t$，同时给八次旗读出加 $u$，
得到固定 $\Xi'$ 上的整张仿射平面
$$
               (s,L)\longmapsto(s+t,L+tK D_*+uD).                       \tag{2}
$$
确实高平方根变为 $S+t$，余式正好增加 $2t(M-S)+uD\bmod E$。
这对原图成立，无需非零守卫。它是 [J44T §1](../J44T/README.md)
常数平移和读出在五槽中的合用。

定义
$$
 Q(\rho,U,V,W)=\rho\big(2W+yU+xV-(2z-xy)\rho\big)-3UV .
$$
$Q$ 与二阶矩阵的行列式线性等价。将原图
$\chi=z-a(y-b)-b(x-a)-A(y-b)-B(x-a)+2AB$ 代入即有
$$
 Q(D)=(A-A_*)(B-B_*),\qquad
         Q(uD+vD_*)=u(u+4v)Q(D).                                      \tag{3}
$$
特别在 $K>0$ 时，平面中有两条独立的方向
$(1,KD_*)$ 与 $(1,K(D_*-4D))$，其四槽部分都在 $Q=0$ 上，
八次速度分别为 $K,-3K$。若 $Q(D)\ne0$，恰是平面内所有这样的方向，
按射影计。即使只取极限目标，把 (2) 的线性部分在
$\operatorname{Gr}(2,5)$ 中取极限，仍有完整的仿射平面留在该截面，
且 $Q$ 在平面方向上的行列式非正。这里不保证两个带首坐标 1 的代表
在极限中仍有限或独立。

## 3　严格主导图中允许 $S_0$ 发散

沿用 [四维外区 §§3–4](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-exterior.md) 的三个严格主导图。
先在各图将 $S_0$ 置零，另以 (2) 加回所需的 $s$。求逆的等效方法是
在新图的低槽方程中把给定的 $L$ 换成
$$
                          L-s K D_*.                                  \tag{4}
$$
$K,D_*$ 是当前形状的函数，必须在**解方程前**替换。用一次主导的
$t=\rho^3$、二次主导的 $t=\rho^2$，下表把每项的允许极阶与 (4)
中相应乘子的极阶上界都写成 $|t|$ 的幂。表列次序为 $8,6,5,3$。

|图及适用符号|低槽允许极阶 $m$|$KD_*$ 极阶上界|$s$ 的附加条件|
|---|---|---|---|
|一次，$jR_3>0$|$(17,17,18,18)$|$(6,6,7,7)$|$s\,t^{11}\to0$|
|一次，$jR_3<0$|$(11,11,12,12)$|$(3,3,4,4)$|$s\,t^8\to0$|
|二次，$R_5$ 两号|$(17,18,17,18)$|$(6,7,6,7)$|$s\,t^{11}\to0$|

第一、三行用 [25 点图 §3](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-polar-25.md) 的下降坐标，
原半差平方是 $\rho^{-8}\epsilon^{-2}$，$\epsilon$ 依次为 $\rho^5,\rho^2$
乘解析单位。故两者 $K$ 都是 $t^{-6}$ 乘单位。一次图的 $a$ 有界，
$b=1/t$，二次图的 $b$ 有界，$a=1/t$。第二行用
[严格四次位移](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-strict-quartic.md) 的十二阶点，
$K=\rho^{-8}\delta/\epsilon^2$，$\delta,\epsilon$ 依次为 $\rho^9,\rho^5$
乘单位，故 $K$ 是 $t^{-3}$ 乘单位。相同的一次旗界给出表中各项。

各图的主控项是前两行的 $t^{18}R_3,t^{12}R_3$ 及末行的 $t^{17}R_5$。
令其为非零有限值，要求其它三项 $t^{m_i}R_i$ 趋零。
原图的实简单中心允许这些归一低槽作小扰动，主控项通过 $t$ 的非零
比例因子解出。第一行用 25 点图的一次中心，第二行选
$t$ 与 $A_9$ 同号，第三行用四维外区 §4 的五行同解。

具体地，把 $t=\epsilon_0 T_0$，其中 $\epsilon_0=|R_i|^{-1/m_i}$ 用
主控槽定义，$T_0$ 在相应非零实中心附近变动。按照各图的归一式，
$t^{m_l}(KD_*)_l$ 是表末列所列的 $t$ 幂乘以中心附近的正则函数。
在 (4) 后，归一方程的改变因而由参数 $s\epsilon_0^{11}$ 或
$s\epsilon_0^8$ 控制，连对中心变量的一阶导数一起趋零。
特别是第二行的提前消元也合法，可将各归一后的低槽作为独立小参数
先解第一组，再连同 (4) 一起代回，或直接在有非零主元的全系统中代入。
简单零点延拓，$K$ 保持正。于是 (2) 平移回来的目标就在 A 的实像闭包中。
这里只用上游的构造和实简单性，不使用分支穷尽或净有向数。

## 4　无需假定五个增长率互异

反设有一列未命中且
$$
 N=\max\big(|s|^{1/16},|R_8|^{1/24},|R_6|^{1/26},
                      |R_5|^{1/27},|R_3|^{1/29}\big)\longrightarrow\infty.
$$
取子列使所有归一量及 $\Xi'$ 收敛。以下四步依次执行。

1. 若沿子列 $|R_3|\ge N^{57/2}$，用 §3 前两行之一。
   $57/2>27$，且
   $26\cdot18<17\cdot57/2,\ 26\cdot12<11\cdot57/2$，
   故三个次要低槽均消失。又
   $16\cdot18<11\cdot57/2,\ 16\cdot12<8\cdot57/2$，故 $s$ 合格。
2. 设 $|R_3|<N^{57/2}$。若 $R_5/N^{27}$ 极限非零，用 §3 第三行。
   $24<27$，且 $26\cdot17<(57/2)\cdot17<18\cdot27$，
   $16\cdot17<11\cdot27$，故全部次要量合格。这里截断点
   $57/2$ 的作用是兼顾前一步的两种三次符号和这一步的五次主项。
3. 若 $R_8/N^{24}$ 或 $R_6/N^{26}$ 极限非零，用 [J49 §2](../J49/README.md)
   的 A 引理，正数 $H$ 由
   $|R_8|/(|\tau|H^7)+|R_6|/(|\tau|H^9)=1$ 定义。
   $H\gg N^{26/9}$，故 $s/H^{16}\to0$，
   $R_5/(|\tau|H^{10}),R_3/(|\tau|H^{12})\to0$，其它所需小量也都成立。
   此处八次和六次之间无须再取严格次序。
4. 余下四个归一余式都趋零，$s/N^{16}\to\pm1$。
   对 $N^{-32}Y(NX)$ 去掉 E，极限是 $X^{32}\pm2X^{16}$。
   [J15 §1](../J15/README.md) 的带号轴开盒给出真实的正则 A 逆。

四种情况都矛盾，得 (1)。只靠坐标轴邻域不能处理前三步中的权次并列。

## 5　复算与断点

固定上游提交 [ebd7f53](https://github.com/nuodeng33/open-math-lean-studies/tree/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis)，使用 Python、SymPy 及 python-flint 0.9.0。
`D` 为该提交下的 `MultiplicationBudget/degree32`。将
`D/synthesis`、`D/a_exchange/boundary_chart` 放入 Python 搜索路径。

~~~text
python -B D/synthesis/a_exterior.py
python -B D/synthesis/a_polar_25.py
python -B D/synthesis/a_strict_quartic.py
python -B ../J49/verify-j49-four-exterior.py --cross
python -B ../J15/verify-j15-all-axes.py --cross
python -B check.py
~~~

本轮独立运行前五项通过。复算中包括 25 点图的五个正中心、两个十二阶点、
严格二次主导的实简单中心、7 比 9 权的十个闭区间和带号轴表。
本目录的最后一项直接核对 (2)、(3)、各表的幂次余量，
并对原位移行的 $S_0$ 项做一次独立的权检查。极限和实隐函数推导以正文为准。

这一结论适用于 A 单图，也使三图共同补集在相同五维截面有界。
还须排除或实现五维内部的空缺。没有完成新结论的 Lean 形式化，
也没有判定 $d(6)$。
