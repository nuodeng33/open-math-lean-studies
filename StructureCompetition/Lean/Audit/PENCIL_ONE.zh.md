# 第十章铅笔选择补篇十　每个中心目标的一个实际乘积方向

固定研究提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 `MultiplicationBudget/general-degree/ONE-DIRECTION.md` 第 1 节及 `PENCIL-44.md` 第 1 节。命名空间为 `StructureCompetition.PencilSelection`。本篇使用实多项式的全部系数。

## 一、全目标定理

`one_direction` 同时给定任意实数 \(M\)。对一切充分负的实数 \(d\)，任取 44 次、首一、43 行为零且第 0–42 行绝对值不超过 \(M\) 的实多项式 \(Y\)，同一组显式函数给出
\[
 H=X^8+\sum_{i=1}^6h_iX^i,\quad L=X^4+dX^2+eX,\quad T=HL,
 \qquad V=\langle1,X,X^2,X^4,H,T\rangle,
\]
\[
 G=H^2(L+c)+Ha+b,\quad
 F=(T+u)(T+v)+s_0G+w_0,\qquad Y=FG+w .
\]
其中 \(a,b\) 次数至多六，\(u,v\in\langle H,X^4,X^2,X\rangle\)，\(w,w_0\in V\)。实际四乘法生成 \(V\)，余量 \(h<0\)，\(F,G\in V^2\) 首一且次数为 24、20。在 \(F+tG\) 上取 \(t=-s_0\) 就得到模 \(V\) 的实际乘积，两个输入均首一十二次。`one_direction_target` 也按先给任意目标、再选充分负尾段的顺序陈述。`TailData.analytic` 证明归一化坐标、\(H,L,T,F,G,w\) 每行对 \(d\) 实解析。归一化坐标在缩放参数零点亦解析。

这里 \(V^2\) 是乘积张成。`H_cubic` 由四次式平方恒等式乘 \(H\)，分离出 \(hHX^3\)，其它各项均为两个已知方向的乘积。再用 \(TX,TX^2\) 得到 \(HX^5,HX^6\)。`square_six`、`square_six_mul` 推出整个 \(\Pi_6+H\Pi_6\subseteq V^2\)，不需其它余量假设。

## 二、整数证书和正确性

在 \(d=-1/2\) 上固定 43 维实参数。按原稿用 \(z_0\) 给 \(e\)，\(z_1,\ldots,z_6\) 依次给 \(H\) 的 6 至 1 行，接着两组四个偏移，标量 \(c\)，两组六次多项式的降幂系数，标量 \(s_0\) 和两个在 \((T,H,X^4,X^2,X,1)\) 上的读出。`seedMap` 返回 \(Y\) 的 0–42 行。`WeakRecipe.centered` 由首项和缺次行证明 44 行为一、43 行为零。`centered44.ext` 将 43 维向量相等升级为普通多项式相等。

`JetNumbers.lean` 的 SHA-256 为 `4e88a21f585804791306c7f7a34cdaccac25dba5babc99e3ec4cdda1c19586b2`。整数来自同一研究提交的 `one_direction_forward.py`、`dyadic_chart.py`、`seven_cubic.py`。可在这些文件所在目录依下式再生成建议值。

```python
from dyadic_chart import UNIT, refine, coefficient_boxes, propose_inverse
from one_direction_forward import SEED, chart
point = refine(chart, [v * UNIT // 10**17 for v in SEED], 11)
_, jac = coefficient_boxes(chart, point, 0)
matrix = [[a // 2**160 for a in row] for row in propose_inverse(jac)]
```

中心 \(p\) 用 \(2^{-224}\) 为单位，矩阵 \(B\) 以 \(2^{-64}\) 为单位。Lean 从所列整数直接复算，证明无须运行 Python。`jetSeed_ok` 与 `jetMatrix_ok` 由 `decide +kernel` 求值。前向多项式运算按升幂存储。`PolyModels` 通过 \(Xf+C(a)\) 的递归等式追踪完整多项式，`PolyModels.product` 证明卷积正确。仅在矩阵乘法时选取低 43 行。

对闭盒 \(\|x-p\|_\infty\le R=2^{-100}\)，`JetModels` 规定标量函数 \(f\) 为多项式，带准确中心值、线性行 \(L\) 和三项上界
\[
 |f(x)|\le m,\quad |f(x)-f(y)|\le l\|x-y\|_\infty,\quad
 |f(x)-f(y)-L(x-y)|\le cR\|x-y\|_\infty.
\]
乘积的第三项上界为 \(c_fm_g+m_fc_g+2l_fl_g\)，由完整差分展开得到。对 \(B\Psi\) 的每一行，内核验证中心绝对值至多 \(2^{-160}\)，线性行逐项距单位阵至多 \(1/512\)，非线性常数至多 \(2^{90}\)。每个矩阵元素绝对值至多 \(2^{26}\)。由 \(43/512+2^{-10}<1/4\) 得 `certified_system`
\[
 \|Bz\|_\infty\le2^{32}\|z\|_\infty,\quad \|B\Psi(p)\|_\infty\le2^{-160},\quad
 \|(x-y)-B(\Psi(x)-\Psi(y))\|_\infty\le \tfrac14\|x-y\|_\infty .
\]
此处对盒内两点估计，避免从中心导数推断整盒可逆。

## 三、压缩、逆函数与恢复

当 \(\|w\|_\infty\le R/2\) 时，\(x\mapsto x-B\Psi(x)+w\) 是闭盒到开盒的压缩映射。固定点给 \(B\Psi(x)=w\)。因此 \(B\) 的像含零点邻域，在同维实向量空间中可逆。取任意 \(\|y\|_\infty\le2^{-135}\)，令 \(w=By\) 即得 \(\Psi(x)=y\)。`SeedSystem.regular` 由迭代映射的导数范数至多 \(1/4\) 证明开盒内每个 \(\Psi\) 的导数均可逆。`monomial_inverse` 借盒内单射性，把选定的逆与局部解析逆相认。`seed_residue` 由盒内 \(e,h_6>0,\ h_5,h_3<0\) 得 \(h=h_3-h_6e+h_5/2-e<0\)。

设 \(r=\sqrt{-2d}\)、\(s=1/r\)。先解 \(s^{44}Y(X/s)\)，其低 43 行均至多 \(Ms^2\)（\(0<s\le1\)）。再把各项按指定权重 \(j\) 送至 \(r^j p(X/r)\)。`dilate_offset` 处理自由读出权重与实际多项式次数不同的情形。\(L,H,T,G,F,w\) 的权重分别为 4、8、12、20、24、44。\(a,b\) 分别用 12、20，\(s_0\) 用 4，\(w_0\) 用 24。余量乘以 \(r^5\)，四次项参数恢复为 \(-r^2/2=d\)。于是所有 \(Y\) 共用由 \(M\) 决定的尾段。恢复和逆映射逐行解析。

## 范围和作者核验

本篇建立一个实际乘积方向和该弱解的正则性。它没有给出同一条铅笔上的第二个实际方向，也没有判定七门误差。`PENCIL-SELECTION.md` 其余根的检验、唯一标记排除和六门联合闭包排除须另证。

入口 `OneDirection`。从 244 源分 9、7、4、6 项扩展，每段在新目录逐源核对并只复用不变制品。新增 26 项以 Lean 4.37.1 `--trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false` 单线程严格编译，逐模块加锁 `leanchecker -v` 全过。公共导入按名检查 1,604 条证明，增加 147 条。全导入 4,134 个互异常量，含 2,770 条定理常量。`collectAxioms` 和 `#print axioms` 逐项相同。278 项无公理，183 项仅 `propext`，20 项仅 `propext` 与 `Quot.sound`，14 项仅 `propext` 与 `Classical.choice`，3,639 项依赖三项标准公理。

按 `StructureCompetition/PencilSelection/` 起算的文件路径排序，新增 26 源的清单 SHA-256 为 `35f0b354dcf5a55e306941702548a98efbe9531b966ec44637b060096ce30bf6`，270 源合计 `5a41df08c44e627d244ffe9349b42ca3928a365d30d4ed7e6cb961c0c90e4e6e`。

```text
Dilation DyadicJet JetArithmetic JetBounds JetCertificate JetChart JetContraction
JetLinear JetNumbers JetPolynomial JetRowCheck JetSeeds JetWeights MonomialSolution
OneDirection RestoredData ScaledPrefix ScaledWeak SeedFamily SeedInverse SeedPrefix
SeedRegular SeedResidue SixRows TailParameter WeakRecipe
```
