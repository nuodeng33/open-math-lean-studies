# 第十章　物理乘法表、幂零延拓与 39 维正则性

承接 [双标记与七门程序](MARKS45.zh.md)，研究基线为同一 `3ffef6aeef231580e742e9387df715ab2098bb6a`。入口 `StructureCompetition.Marks45.BoxDerivative`。覆盖 [NIL-SECANT-44-CHECK](../../../MultiplicationBudget/general-degree/NIL-SECANT-44-CHECK.md) 第 1、7 节和 [NIL-PHYSICAL-44](../../../MultiplicationBudget/general-degree/NIL-PHYSICAL-44.md) 第 1、3 节中的坐标变换及表约化。解析性结论不附加具体中心处的秩、横截或解数假设。本篇尚未计算特定中心的导数矩阵。

## 相异位置的坐标

给定对称量 \((\sigma,\pi)\) 且 \(\Delta=\sigma^2-4\pi>0\)，定义 \(p=(\sigma-\sqrt\Delta)/2,\ q=(\sigma+\sqrt\Delta)/2\)。`ordered` 逐项取十三个仿射函数在 \(p,q\) 的值。`forget` 读回截距、斜率、根和与积。`orderedEquiv` 是以 \(p<q\) 固定标号后的双射，域中不排除 \(\pi=0\)。`ordered_smooth` 和 `forget_smooth` 在相应开集上证明实解析。用两个局部恒等式取导，`positionDerivative` 给出连续线性同构，`regular_change` 对任意输出证明正则性双向等价。`coordinateEquiv` 和 `regular_coordinates` 再把分块表示接回 `Fin 39 → ℝ` 的通常坐标。`strict_open` 包括两处实际臂判别式和第四乘积枢轴在内的全部严格条件。

## 多项式延拓

把 \(U^4=AU^2+BU+D+\mu t\) 的四个系数作为独立变量，连同原来 39 维，组成 43 个实变量。各系数在 `MvPolynomial Keys ℝ` 中定义。`Formula` 先保留 \(t,U\) 两个生成元，用带符号的有限和与积表示每个原始运算。`Formula.expanded` 证明每项原始表达式都与完整单项式展开相等。`Formula.bound` 控制每个出现的单项式 \(t^iU^j\) 的权 \(4i+j\)，两个因子和输出的上界分别为 \(20,24,44\)。`lowerForm_eq`、`upperForm_eq`、`outputForm_eq` 对任意多项式 \(t,U\) 证明外推前的形式表达式与上一批原始 \(G,F,Y\) 相同。

记单项式在槽 \(k\) 的约化系数为 \(L_k(i,j)\)。\(j<4\) 时它是 \(k=4i+j\) 的示性函数。`reduce` 递归为
\[
 L_k(i,j+4)=A L_k(i,j+2)+B L_k(i,j+1)+D L_k(i,j)+\mu L_k(i+1,j).
\]
每项严格降低 \(U\) 次数，且不增权。`model_polynomial`、`shape_polynomial` 给每个活动槽和形状坐标一个实际多元多项式。`model_smooth`、`shape_smooth` 分别给出对全部表项及 39 参数联合的 `ContDiff ℝ ω`。在 \(s_\tau=(-a\tau^2,-b\tau^3,-c\tau^4,\tau^4)\) 上，`model_path` 和 `shape_path` 也覆盖 \(\tau=0\) 和正负两侧。

令 \(t=X^4+aX^2+bX+c,\ U=\tau X\)。`physical_entry` 用 \(j\) 强归纳逐个单项式证明 `Physical45.entry` 取出的坐标等于 \(\tau^{k\bmod4}\) 乘上述多项式在 \(s_\tau\) 处的值。`formula_entry` 推广到权不超过 44 的任意表达式。故
* 任意 \(\tau\ne0\) 时，`model_physical` 的 39 个值恰为原始输出在 `Physical45.active` 中的全部指定槽，`physical_regular` 给出与有序实坐标正则性的双向等价。
* `shape_physical` 取得 \(G\) 在 \(16,12,8,4\) 四个纯槽的系数。这里无需 \(\tau\ne0\)。
* 在表值为零时，`nil_slot` 和 `reduce_zero` 保留且仅保留 \(j<4\) 的原始项，直接得到 \(U^4=0\) 的槽多项式。零表值上的模型以该延拓定义，不能用带 \(\tau^{-(k\bmod4)}\) 的物理读槽公式直接代零。

## 盒坐标与形状

`nil_pure` 证明全部纯槽的值可按 \(t=X,\ U=0\) 后的普通多项式系数读取。令 \(x,y,d\) 表示三个对应截距，\(r,s,e\) 分别为 \(x,y,d/2\) 的斜率，\(b=d/2\)。则幂零表 \(G\) 的四个形状坐标依次为
\[
 \begin{aligned}
 &x+y-2\pi e,\\
 &\phi_3+2xy+b-2\pi rs,\\
 &\phi_2+xy^2+yb-\pi(2rys+xs^2+se+2be)-\sigma\pi(rs^2+e^2),\\
 &\phi_1 .
 \end{aligned}
\]
`pure_formula` 还保留最高项和常数项。替换 \(x,\phi_3,\phi_2,\phi_1\) 四个截距后，先恢复 \(x\) 再恢复另外三项，`nilEquiv` 给出全局双射及解析正逆变换。

`decodeBox` 以正间距 \(\delta\) 替代最后的 \(\pi\)，先令 \(\pi=(\sigma^2-\delta^2)/4\)，再反演上述截距替换。`boxEquiv` 双向等价于两实根相异的坐标域。`box_pure` 给出幂零表形状就在盒子的四个指定坐标内。`boxShape` 在一般表上仍取真实 \(G\) 的形状。`box_smooth`、`box_shape_smooth` 证明表与盒内坐标联合实解析，`box_regular` 保留全 39 维导数可逆性，`box_physical` 接回普通乘法。

## 作者核验

从 22 源起点分 9、8、9 三段增加 26 源。第一段另从源严格重建并重放 26 项 `SemiGeometry`、`IsolatedGaps`、`Physical45` 依赖。全部新增模块单线程 Lean 4.37.1 `--trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false` 编译，逐项加锁 `leanchecker -v`。跨包合查中曾发现自动生成的 `Formula.apply.eq_def` 同名方程。`Terms` 改为直接导入 `PrefixForms` 后从新目录重建，全量复查无同名冲突。全部 48 源有 227 个公开具名证明，727 个互异常量含 507 个定理常量，逐项 `collectAxioms` 与 `#print axioms` 一致。34 项无公理，40 项仅 `propext`，653 项用三项标准公理。

按 `StructureCompetition/Marks45/` 起算完整路径排序的 `sha256sum` 行表摘要如下。

|入口|源数|累计 SHA-256|
|---|---:|---|
|`OutputForms`|31|`76d59e5c25c14e0d28d426059f0ef446c874878e262febf16a9840481c73e5f3`|
|`Agreement`|39|`0df317592f9270f7c0a5709c9eb991b923f5d0d1dbe7c1358970cfffbeba291b`|
|`BoxDerivative`|48|`44ac7a21ae1760b16d21cfc1871cc8ffc540dc3f97e8a47dceaf3b0c181492ef`|
