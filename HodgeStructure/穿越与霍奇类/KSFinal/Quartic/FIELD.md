# 一个周期所需的最少坐标自由度

## 问题

在固定 $d>0$ 的有理空间
$$
 V_d=\langle-d,1,1,-1,-1,-1,-1,-1\rangle
$$
中令 $F(v)$ 为 [实际有理表](../../KSSpectral/KSFullFrame.lean) 的线性组合。单位正交标架 $(x,y)$ 给出
$$ J(x,y)=F(x)F(y),\qquad J^2=-I.$$
对 $W=\mathbb Q^{32}$ 上任意有理张量 $T\in W^{\otimes n}$，设 $D_J T$ 为把 $J$ 放入每个槽后求和，定义见 [逐槽实现](KSFinalTensorSlots.lean)。我们要求
$$
 D_{J(x,y)}T=0
 \quad\Longleftrightarrow\quad
 D_{J(u,v)}T=0\ \text{对所有实单位正交标架 }(u,v),
$$
而且同一个 $(x,y)$ 对所有 $n,T$ 有效。满足此条件的单位正交标架，其全部坐标的有理线性张成维数至少为四。在任何包含这些坐标的有限数域中，域次数也至少为四。下面给出的显式标架恰好取到这个下界。

## 公式

正轴按坐标 $1,2$ 记为 $A,B$。负轴按 $(0,3),(4,5),(6,7)$ 配对，记为 $(C_i,D_i)$，其平方为 $-r_i,-1$，其中 $(r_1,r_2,r_3)=(d,1,1)$。写
$$
 s=\sqrt2,\qquad t=\sqrt3,\qquad (\xi_1,\xi_2,\xi_3)=(s,t,st).
$$
取
$$
 S=2d+9,\qquad h=(100+d^{-1}+S)^{-1},
$$
$$
 a=\frac{1+Sh^2}{1-Sh^2},\quad b=\frac{2h}{1-Sh^2},\qquad
 c=\frac{1+11h^4}{1-11h^4},\quad e=\frac{2h^2}{1-11h^4}.
$$
直接使用
$$
 x=a A+b\sum_i \xi_i C_i,\qquad
 y=c B+e\sum_i \xi_i D_i.
$$
两向量支集不交，且 $a^2-Sb^2=c^2-11e^2=1$。因此精确标架的坐标已经在 $\mathbb Q(s,t)$ 内，无须再扩域归一化。[域的构造](KSFinalQuarticField.lean) 用 $1,s,t,st$ 四个向量的乘法封闭、线性无关及有限维性证明所得实子域次数正好为四。

[参数检验](KSFinalParameters.lean) 还证明
$$
 abce>0,\qquad (bc)^2r_i-(ae)^2>0,\qquad
 16(4d+45)(be)^2<(ac)^2 .
$$
第二项在接口中只要求非零。构造取 $h$ 满足 $0<h<\min(1/100,d)$ 与 $Sh<1$。因而 $1\le a,c\le2$、$2h\le b\le3h$、$2h^2\le e\le3h^2$。这些初等界已足够保证分离。

## 为什么次数不能再降

若全部坐标都在维数 $k<4$ 的有理子空间 $S_0\subset\mathbb R$ 内，取有理线性映射
$$
 V_d\longrightarrow S_0\oplus S_0,\qquad
 v\longmapsto(\langle v,x\rangle,\langle v,y\rangle).
$$
因 $2k<8$，存在非零有理核向量 $v$。则 $F(v)$ 与 $F(x),F(y)$ 各自反交换，故与 $J(x,y)$ 交换。但它不可能和所有周期都交换，否则 [全周期正交性](../Half/KSFinalSharpFour.lean) 使它与各条轴迹正交，逆公式推出 $v=0$。

这已经给出了二阶张量的失败例。以 $\chi$ 表示原表的非退化交替配对，满足 $J\chi+\chi J^t=0$。于是
$$
 D_J(F(v)\chi)=[J,F(v)]\chi.
$$
由此单周期若能检验全部有理张量次数，必能检验全部有理自同态。Lean 在 [tensor_two_iff 与 pair_intertwines](KSFinalTensorPair.lean) 中对任意有理矩阵完成该桥接。此处的二阶张量不要求交替。结论是任意有理张量检测所需的最小坐标域次数，不能据此自动改成只检验一张特定四式的最小次数。

与 [四个有理标架](../Half/FOUR.md) 的计数并不矛盾。那里限制每个标架都在 $\mathbb Q$ 上，此处允许一个实标架含代数数坐标。四次域内的单点解把四条独立的有理条件放在同一真实周期中。要使它们连同括号能恢复全部无穷小旋转，仍须验证 [分离与生成](LIE.md)。

## 对定义域的提醒

以上结论关乎实周期域中一对向量的坐标。一个具有有理极化的复环面可以是复阿贝尔簇，仍不必在 $\overline{\mathbb Q}$ 上有模型。这里尤其不能从 $x,y$ 坐标为代数数推断有这样的模型。

按通常解析与代数对应理解这份 32 维一次上同调，结论甚至朝相反方向。$J$ 的矩阵代数，取合适的有理辛基并在 $\overline{\mathbb Q}$ 上解复特征空间，约化 Siegel 周期就有代数坐标。另一方面，有理 Hodge 自同态维数为八，来自 [Once 的分类](../Once/RECOVERY.md) 和单周期完整性。因而不可能含有 32 维的交换半单代数。若阿贝尔簇有代数数域上的模型，[Shiga 定理 M](https://www.numdam.org/article/AST_1992__209__293_0.pdf#page=3) 将迫使它具有复乘，与上述维数矛盾。这一段使用外部定理，未纳入 Lean 声明。
