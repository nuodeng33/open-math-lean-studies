# 第十章铅笔选择补篇二：有限根和平行端的误差极限

原稿固定为 `084c682fdabdd61b3dacb44b6bfecb195a22f322:MultiplicationBudget/general-degree` 下的 `PENCIL-SELECTION.md` §§2–3、`TWO-MARK-PROJECTION.md` §§5–6 及 `PARALLEL-REPAIR.md` §§3–4。前文的实四门前缀、误差空间和根检验见 `PENCIL_DIRECTIONS.zh.md`。

## 移位、极限与独立性

`ShiftRoot` 在移位 \(\tau\) 下明确计算倒数多项式和向量
\[
 P_\tau(z)=1+(p_1+2\tau)z+p(\tau)z^2,\qquad
 B_\tau(z)=\beta+z(B'+2\tau\beta)+z^2 B(\tau).
\]
若 \(a\) 通过 `GoodRoot` 且 \(d=a-\tau\ne0\)，则 \(z=d^{-1}\) 为简单根，\(B_\tau(z)=B(a)/d^2\)，其与 \(\beta\) 的行列式非零。`GoodRoot.shift_values` 给出式 (2) 的四个值 \(m_a/d^3,\alpha_a/d^3,\nu_a/d,j_a/d^3\)。证明不使用 \(p(\tau)\ne0\)。

`Adjusted RayLimit EndSequence` 将实际误差写成
\[
 e=\frac{\operatorname{error}(t)}{t-\tau},\qquad
 M^{-1}=\frac{p(t)}{(t-\tau)^2}=P_\tau((t-\tau)^{-1}).
\]
`EndGuard.adjusted` 保留两处真实乘积，`EndGuard.adjust_scale` 把 \(e/M\) 化为根处连续的形式。`GoodRoot.escape` 在 \(h\ne0\)、`Realizes` 成立且 \(d\ne0\) 时给出一列 \(s_n,t_n,M_n,e_n\)。每一项满足 \(M_n>0\)、\(e_n\in\mathcal D\)、\(|s_n-t_n|>n\)，并在两位置同时得到 \(F+\tau G\) 与 \(G+e_n\) 的真实标记。这里 \(s_n\to d,\ M_n\to+\infty\)，且
\[
 \frac{M_n}{t_n}\longrightarrow d^2\frac{-2d\,j_a}{h\alpha_a^2}\ne0 .
\]
故第二位置的绝对值趋于无穷。`CoeffLimit` 对所有多项式系数逐项取极限。归一化 \(e_n/M_n\) 收敛到固定低次代表 `Chart.ray`。

`LowDistinct` 从 6、5、3 三个系数依次消元，证明 \(\mathcal D\) 与 \(V\) 仅交于零。`Ray` 中 `ray_modulo` 给出该极限模 \(V\) 的表达式
\[
 -\frac{\alpha_a}{2d^3}L\left(R-\frac{j_a}{h\alpha_a}L\right).
\]
这就是式 (3)。`GoodRoot.ray_not_old` 说明其不在 \(V\) 内。对两个可用根，若 \(j_a/\alpha_a\ne j_b/\alpha_b\)，`independent_rays` 证明两个方向的任意实线性组合落入 \(V\) 时两个系数都为零。若移位恰好命中一个根，此处只使用余下的可用根。

## 平行方向

`Midpoint` 从任意小邻域里的交点，选取距极限中点至多比可行距离下确界多 \(1/R\) 的点。这样得到定义在整段充分大实数 \(R\) 上、趋于原稿中点的选择。`ParallelRay ParallelEscape` 在 `GoodInfinity`、\(h\ne0\)、`Realizes`、\(G\ne0\) 下证明 `GoodInfinity.escape`。对所有充分大 \(R\)，两标记位置为 \(m(R)\pm R\)，保持 \(G\)，共同上因子修正 \(E(R)\in\mathcal D\)。按原稿三行次序，
\[
 \frac{-4E(R)}{R^2}\longrightarrow
   (\lambda-r)\big(2\beta-(\lambda+r)(u,v),\ -h(\lambda+r)\big).
\]
该向量不在 \(V\) 内。由 \(G\ne0\)，修正和乘积误差 \((F+E)G+v-(FG+v)=EG\) 各有一个固定系数的绝对值趋于无穷。这里 \(v\) 可任意固定。这一断言针对构造的选取，并未量化到所有可能的乘积对。

## 排除一条连续规则

`Position OneRule` 直接对两个首一十二次因子相乘的实际多项式取第 20 行，读出相对 \(F\) 的位置。若 \(F,G\) 首一且次数为 24、20，所需组合落在两真实乘积与 \(V\) 的张成内，并且一位置命中要求的坐标，独立的 24、20 行迫使该乘积恰好标记所需组合。`no_single_rule` 对两个有界连续位置函数分别使用不动点的介值证明。若原铅笔的真实标记至多一个，两位置会在同一点重合，矛盾。`no_compact_rule` 允许仿射实直线连续映入任意紧空间后再连续读两个位置。这一必要性不以操作数自身的有界性为前提。原始标记的唯一性是显式假设，本批未证明两条连续规则充分。

## 核验

新增 11 份 `Position OneRule LowDistinct ShiftRoot Ray Adjusted RayLimit EndSequence Midpoint ParallelRay ParallelEscape`，与上批相同的路径清单算法给出 `df719eaf475809e93d617c39f4dadac5b6008658ec5396091bfb5947ebdc91d8`。合并 61 份源清单为 `b9cdf1209cac998edb3dd05f2782b5130c0277f4b74fe88811eba29bd27a07a9`，入口为 `StructureCompetition.PencilSelection.Sixth` 和 `StructureCompetition.PencilSelection.ParallelEscape`。作者侧在固定 Lean 4.37.1 与锁定依赖下逐源 `--trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false` 合并重编，无诊断。新增 54 个具名证明，合计 483 个逐项 `#print axioms`。全导入 1,384 个常量，877 个定理条目，均无重名。全量 `collectAxioms` 与逐项打印一致，依赖仅在 `propext`、`Classical.choice`、`Quot.sound` 的子集。61 个模块分别 `leanchecker -v` 重放全部成功，重放前后源摘要一致。本记录不替代独立复核。
