# 第十章铅笔选择补篇一：任意方向的两个真实乘积

## 结论与输入

固定原稿 `084c682fdabdd61b3dacb44b6bfecb195a22f322`，目录 `MultiplicationBudget/general-degree`。本批对应 `PENCIL-SELECTION.md` §§1–2 的式 (1)、`TWO-MARK-PROJECTION.md` 的有限根方法及 `PARALLEL-REPAIR.md` §3 的平行方向。前 34 份的程序、前缀和障碍分别见 `PENCIL_SELECTION.zh.md` 及 `PENCIL_OBSTRUCTION.zh.md`。

`Realization.lean` 的 `chart_exists` 从任意固定前缀 \(P\)、两个首一实多项式 \(F,G\in V^2\) 及次数 24、20 构造 `Realizes P F G D`。这一步没有附加根检验。`AllDirections.lean` 的 `preserving_the_pencil` 在同一张图 \(D\) 上要求 \(h\ne0\)、两个不同实数 \(a,b\) 通过 `GoodRoot`、以及 `GoodInfinity`。令 \(F_0=F+b_0G+v\)，其中 \(b_0\in\mathbb R,\ v\in V\) 任意。对每个 \((x,y)\ne(0,0)\) 和任意实数 \(R\)，得到
\[
 d,e\in\mathcal D=\langle LX^2,LX,X^3\rangle,\quad xd+ye=0,
 \quad V+\langle F_0+d,G+e\rangle
\]
由原先四门和两个首一十二次因子的乘积门准确生成。两个位置均为有限实数，彼此不同，间距大于 \(R\)。两新因子在所有普通次数至少七的行保持原值，整个指定多项式 \(xF_0+yG\) 属于输出空间。\(d,e\) 可以依赖方向和间距。此结论不保证 \((F_0+d)(G+e)=F_0G\)。

`GoodRoot` 检查简单根与 \(C_i,\alpha_i,j_i\) 非零。实际证明未要求 \(\nu_i\ne0\)、符号次序或两个 \(j_i/\alpha_i\) 不等。`GoodInfinity` 检查 \(\det(B',\beta)\ne0\) 和 \(\lambda\ne r\)。这两组都是定理的显式假设。由任意首一中心 44 次目标产生带完整守卫的同一弱解、原稿数值盒的收缩及复原伸缩未包含在本批中。

## 证明对应

* `Vectors Repair Chart Realization` 用 \(p,2b,2z,2w\) 记六个平方坐标。设 \(\Delta=(u,v)/h,\ J=b_1b_2/p-w\)，取二维量 \(\ell=s b-z-J\Delta\) 与标量 \(c=J-hps^2/2\)。`correct` 在低三行作用为 \(-(\ell+c\Delta,c)/2\)。对 \(p>0\)，以 \((\sqrt p,s\sqrt p,b_1/\sqrt p,b_2/\sqrt p)\) 构造差向量，`repaired` 直接给出两个 \(V\) 中首一十二次多项式，使乘积与所需值之差在 \(V\) 内。
* `Reciprocal EndData EndScale EndMatch` 对有限移位 \(\tau\) 保留第一位置 \(t\) 的原坐标，第二位置为 \(1/y,\ y=p(t)c\)，\(c\) 为求解变量。通过多项式除法消除倒数位置在零处的表观奇点。缩放的二维方程由克拉默法则解出；根 \(a\ne\tau\) 处两缩放量为 \(\nu_a,\alpha_a/(a-\tau)\)。最后一行在根处恰为
  \[
     \frac{h\alpha_a^2}{2(a-\tau)}\,c+j_a.
  \]
  `EndGuard.equal_error` 将三行相等转回同一多项式修正。`complete` 给出位置 \(t-\tau,1/y-\tau\) 上的两个真实乘积，保留 \(F+\tau G\)。
* `EndContinuity EndExistence Finite` 在上式非零斜率、非零截距下，对每个指定邻域及间距阈值利用介值定理求解。简单根保证能从 \(p>0\) 侧靠近。两根择一避开 \(\tau\)，所以 \(\tau\) 本身是根时也成立。这里的移位依赖阈值足够证明每个方向的存在性。
* `ParallelData ParallelLimit ParallelScale ParallelOpen AllDirections` 令 \(w=1/R\)，位置为 \(m\pm1/w\)。缩放平方数据为 \(M\pm wN\)，其中 \(M=D_{\rm top}+w^2D(m)\)，\(N=D_{\rm linear}+2mD_{\rm top}\)。`gap_difference` 将两个有理项之差精确写成 \(2w\) 乘零处连续的表达式。相应斜率为 \(\ell\pm wc\)。解二维方程后，最后一行在 \(w=0\) 处成为
  \[
    h(\lambda-r)^2m+\eta-\tfrac h2(p_1\lambda^2+2\lambda\theta).
  \]
  `GoodInfinity.all_large` 对一切充分大的实数 \(R\) 给出两个位置，保持 \(G\)。有限方向与此方向合并得到原稿 (1)。本批没有从介值定理推称解析依赖性。

## 核验

以上 16 份按 `StructureCompetition/PencilSelection/*.lean` 相对路径排序、逐份 SHA-256 后用双空格连接路径并以 LF 结束，各行串接再散列为 `840ecbf9ec756a9793c57eb3a9c0ba9de6ef2c0072cc810c45f50decaf7c5c11`。和前 34 份合并，双入口 `StructureCompetition.PencilSelection.Sixth` 与 `StructureCompetition.PencilSelection.AllDirections`，50 份清单摘要为 `75b7ae36ae0cba9af975f028e59be8284dba9b4618dcf04208cd8222d72c000c`。新增 111 个具名证明，合计 429 个。

在独立开发目录核对 Lean 4.37.1、清单及锁定依赖后，逐份 `--trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false` 重编，50 份均无诊断，逐个模块 `leanchecker -v` 重放通过。逐项 `#print axioms` 覆盖 429 个具名证明。`import all` 扫描 1,244 个常量，含 763 个定理条目，全部名称互异；逐项 `collectAxioms` 与 `#print axioms` 相符，依赖限定在 `propext`、`Classical.choice`、`Quot.sound` 的子集。源清单重放前后相同。以上为作者侧自检，第三方独立审查另计。
