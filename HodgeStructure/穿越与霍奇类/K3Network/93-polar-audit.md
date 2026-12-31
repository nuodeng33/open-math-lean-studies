# 二十一方向接触解的核内算术证书

[上一份](./92-contact-certificate.md)的几何提升仍是手证。这里把用到的模三十一运算另外写成 Lean，改用一元多项式同时编码二十个余点，另用一份 Bézout 关系检验八次曲线的光滑性。两项都与 [NumPy 检查](./polar-check.py)的算法不同。

## 一　核内检查的对象

入口为 [PolarSmooth](./PolarSmooth.lean) 的 `Polar.arithmetic`，调用 [PolarFinal](./PolarFinal.lean) 的 `Polar.certificate` 和附加的三角阵求值定理。

* [PolarRank](./PolarRank.lean) 证明模三十一有右逆的矩形表行无关。结论逐一量化任意自然数系数和每一枚行指标。三份秩证书都使用这一证明。
* [PolarData](./PolarData.lean) 从齐次系数、指数列表及偏导开始算，核对 $D,T,p$ 的求值、偏导、切向消失和十五点四次求值秩。样本上十五点都避开 $B=0$。从满秩可知删去任一枚仍有三点不共线，否则用一张含余下十四点的直线乘一张过该枚点的三次式就与满秩矛盾。
* [PolarContact](./PolarContact.lean) 核对无穷远因式、可分性及七份余式，再取真实极点权在二十五点上求和。与十五份值条件合在一起，得到二十四行、三十七列。给定向量被这张表消去，二十四行线性无关。余下十五条切导数条件已经在前一模块逐点核算。
* [PolarResidue](./PolarResidue.lean) 给一个首一二十次式 $P(t)$，系数和坐标 $X(t),Y(t)$ 都按升幂排列。在 $\mathbb F_{31}[t]/P$ 内要求
$$
 \begin{gathered}
  Y-2X=t,\qquad P(2)=25,\quad P'\text{ 可逆},\\
  c(X,Y,1)=N(X,Y,1)=0,\\
  F_x F(c_x F_y-c_y F_x)(c_x N_y-c_y N_x)\text{ 可逆}.
 \end{gathered}
$$
最后一行也在 $(X,Y,1)$ 取值。所有所需乘法列成五十六份等式，包括从 $1,X,Y$ 生成用到的单项式表，复算各多项式与偏导、积与逆。五次单项式在该二十维商上各取余式系数，另附 $p$ 处求值，核对这二十一行无关。
* [PolarDecode](./PolarDecode.lean) 将乘法见证从大整数还原为逐项卷积。以 $65536$ 为基，把两张有非负系数的列表按升幂打包。检查的是
$$
       [x][y]+[P][q]=[z]+31[t_0].
$$
各项除 $t_0$ 外皆至多三十，$t_0$ 各项至多二千。由长度界，左边每位至多 $2\cdot21\cdot30^2$，右边至多 $30+31\cdot2000$。由核内证明的无进位解包定理，对列表中每份见证和任意系数位置 $i$，$xy+Pq$ 的第 $i$ 项模三十一恰为 $z$ 的第 $i$ 项。
* [PolarSmooth](./PolarSmooth.lean) 给三张十二次式 $U_i$，在自然数 $x+y<20$ 的全部二百一十个点核对
$$
     (U_0 c_x+U_1 c_y+U_2 c_z)(x,y,1)=1\pmod {31}.
$$

## 二　从表到几何使用的手证

最后的求值关系说明 $U_0 c_x+U_1 c_y+U_2 c_z=z^{19}$。确实，在 $x=0$ 有二十个不同的 $y$ 值，差式次数至多十九，故可除以 $x$。继而在 $x=1$ 有十九个不同值，商可除以 $x-1$。逐行至 $x=19$ 即得零多项式。故仿射图无奇点。无穷远处由八次二元式无重根保证。至于 $F$，仿射临界处 $F$ 不为零，无穷远最高次项是 $26(x^6+y^6)$，亦无重根。

由一元式的可分性及 $Y-2X=t$，得二十枚不同余点。其 Jacobian 可逆，排除与已有二重零 $T$ 重合。$F_x$ 可逆且取 $z=1$，排除已扣除的另外两批支撑。因此这二十点用尽余下长度。$p$ 的读数是 $-c_z(p)/c_y(p)=2$，由 $P(2)\ne0$ 与其余读数分开。商上的五次求值等同于在分裂域上逐点求值。这一段从有限表读出几何结论的解释、Bézout 定理和第九十二份的混合特征提升均未形式化。

## 三　重建与公理

使用 [polarx-replay.py](./polarx-replay.py) 与 [POLARX-PATHS.txt](./POLARX-PATHS.txt)。可在本目录运行

```text
python polarx-replay.py --packages /path/to/.lake/packages
```

本机核验使用 Lean 4.37.1，依赖版本见脚本。八个本地模块由源码在临时目录中依次以 `--trust=0 -j1 -M 3200 -DwarningAsError=true` 构建，定理审计入口为 [PolarExtended](./PolarExtended.lean)。[运行记录](./POLARX-PASS.txt)核对了五十一项定理的公理，均在 `propext`、`Classical.choice`、`Quot.sound` 三项之内。从 `Polar.arithmetic` 到其余五十项的证明项路径全部检出。八个模块的本地内核回放及 `leanchecker --fresh PolarExtended` 均通过。

证明项观察器只读编译后环境，不被定理模块导入。以上回放证明的是所列算术证书。它与从这些算术数据到复几何的手证共同使用，不代表已经形式化了完整几何构造或原始行列式的代数性。
