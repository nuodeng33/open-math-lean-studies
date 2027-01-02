# NodeGysin　两族极大平面差如何取回任意顶陈类

对应 [node-primitive-III](../node-primitive-III.zh.md) 和 [XII](../node-primitive-XII.zh.md)。主入口是 [NodeGysin.transfer_all](./NodeGysinOutcome.lean)。本包对 Chern 类级数部分给出不分根的第二种证明。几何符号均按参数化直线约定。

## 输入与终点

三个交换环 R、S、T 在几何上分别取底、$\mathbf P(A)$、$\mathbf P(V)$ 的整 Chow 环，也可同时取其偶次上同调环。Lean 名称 R 表示系数环，几何中秩 $r$ 的商丛 $F/A$ 的总陈类用 H.cR 表示。

* M.d 是第一份射影丛的相对维数 $a-1$，N.d 是第二份的相对维数 $h-r-1$。两份 Bundle 输入包含投影公式、低次推前为零及首档起推前给 Segre 系数。第二份另要求次数 $0,\ldots,\mathrm{N.d}$ 的展开存在，以及第零阶 Segre 系数为一。
* H 是第一份丛上的子商数据。H.F、H.A、H.cR、H.G 是 $F,A,F/A,G$ 的总陈类，H.U 是 $\mathbf P(A)$ 上 $F/\lambda$ 的总陈类，H.segV 对应 $V=A\oplus G$ 的 Segre 级数。四个乘法恒等式及 H.line 只用 Whitney、重言线与 $G=((U_{\rm amb}\otimes\mathcal O)/F)^\vee$。
* plane 表示 $f^*[\mathbf P(U_{\rm amb})]$。几何由超额交给出这一类的推前，输入 excess 正是独立写出的有限和
$$
       \pi_{A*}\sum_{i+j=r+a-1}(-1)^i c_i(F/\lambda)\,\xi^j .
$$
另取 primitive 输入，即 $q=2\cdot{\rm plane}-\xi_V^{h-1}$ 乘 $\xi_V$ 为零，来自二次曲面的两族平面差被超平面杀掉。

由这些输入，入口一次给出 $\pi_* q=(-1)^{r+a-1}c_r(F/A)$，$q=0$ 当且仅当 $c_r(F/A)=0$，并对一切整数值读数给出两端全部乘积的读数集合相同，对一切有理值读数给出全零性等价。取整次数及有理次数即得到所需整交数和数值测试。$r+a-1$ 与手证的 $r+a+1$ 同奇偶性。底环可有挠，未除以二。

## 系数证明

[Series](./NodeGysinSeries.lean) 中，级数 $\Delta=(1-\xi t)^{-1}$ 直接以系数 $\xi^j$ 定义。对偶 dual 把变量 $t$ 换成 $-t$，记 $c^-(W)=c_{-t}(W)$。$U=F/\lambda$ 满足
$$
 c_t(F)=(1-\xi t)c_t(U),\qquad
        2c^-(U)\Delta=c^-(F)\Delta+c^-(U).
$$
后一个式子由第一个及系数卷积推出，两个 $F$ 都省略拉回符号。取 $j=r+a-1$ 次并推到原底，[Push](./NodeGysinPush.lean) 的 projection 与 moment 给
$$
        2\pi_{A*}[\ t^j\ ]\,(c^-(U)\Delta)
         =[\ t^r\ ] c^-(F)s(A)
           +(-1)^j[\ t^r\ ]c_t(F)s(A).
$$
[Top](./NodeGysinTop.lean) 完成这一步以及有限和与上述系数的对应。[Segre](./NodeGysinSegre.lean) 把两项分别化成 $s_r(V)$ 与 $(-1)^j c_r(F/A)$。扣去另一枚超平面幂的推前即得带号公式。

[Moments](./NodeGysinMoments.lean) 从推前低档为零和首档为一恢复展开的末项，逐项递降证明全部矩为零强迫原类为零。[Pair](./NodeGysinPair.lean) 以 $\xi_V q=0$ 把任意测试乘积缩到常数项。[Main](./NodeGysinMain.lean) 合并系数计算，进一步消掉整体符号，得到所有乘积读数。最后 [Outcome](./NodeGysinOutcome.lean) 从有限和输入出发联结上述每个结论。

没有在 Lean 中定义复射影簇、几何循环或 Chow 理论。使用的初始几何公式及真实丛构造仍为手证。没有从任意未知代数性的有理霍奇类构造出所要求的代数丛，也不以这个整系数恒等式宣布原问题解决。

## 核验

固定 Lean 4.37.1、mathlib 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf 和 [verify.py](./verify.py) 中的全部依赖提交。运行 python verify.py --packages 并指定预编译依赖的 .lake/packages 目录。按 --trust=0、-j1、-DwarningAsError=true 干净重编，限制公理至 propext、Classical.choice、Quot.sound。观察用 [PATHS.txt](./PATHS.txt) 仅查证明项中的常数路径，没有被任何定理文件导入。

[核验记录](./AUDIT.txt) 包含 9 个本地模块的干净重编、40 个声明的公理检查、主入口到其它全部 28 个定理的实际证明路径、9 个模块的逐项回放和 leanchecker --fresh NodeGysinAudit。上述步骤已通过。依赖库未重编。
