# 第七章第三关 · Intrinsic 及其原稿接口

## 结论

**稳定策略的两个同时最小值、适当实现、最后一步的覆盖数跳变通过数学核对。完整同伦结论按条件通过。** 本次核对的 100 个 Intrinsic 模块中，三种限制空间上的半代数同伦等价已经归约到有界相容剖分。要把该结论列为无条件，还要在章级入口把任意维数的 `CanMark` 实例传给 `bounded_of_mark`。这个前提不影响适当实现取得两个同时最小值的证明。

我未编写 Intrinsic 这些模块，也未借用作者或其他审稿人的报告。本人另负责 ProjectionBands 的根覆盖、重心细分、区间伸缩及标记接口。这些文件不在本次审查的 Intrinsic 导入闭包内。本报告不承担该剖分构造的独立审查，也不替代第四关冷构建。

| 核对范围 | 清单或原稿 SHA-256 |
| --- | --- |
| [INTRINSIC.md](../../INTRINSIC.md) | 67ac499b9028c054fe446403edf8af1d7c32487dfe17e4a3d8e46be0e30919d2 |
| [STABLE-CORE.md](../../STABLE-CORE.md) | 5b245921b44641a36413199cb860709a4cd4aef07d255ff4a1f9df4e778806c7 |
| [PROPER-CORE.md](../../PROPER-CORE.md) | 0ff9dbd1e26299f54df26b74dae06f23ff9b9bf7f988546f874eec54bb645ed3 |
| Intrinsic 下 100 个 Lean 源文件 | 92d444851815557a0b26976f347d3c92e5091d0699cde1c17ac03e08eafef294 |

源码按 LF 规范化，文件名到 SHA-256 的字典以键排序、无空白 JSON 计算摘要。两处入口 [MarkProvider](../StructureCompetition/Intrinsic/MarkProvider.lean) 和 [SharpProjection](../StructureCompetition/Intrinsic/SharpProjection.lean) 各自到达 96、7 个组内模块，去重共 100 项。导入次序可拓扑排序。前者只从剖分部分引入 `Triangulation.Realization` 的抽象接口。未发现以待证最小性、同伦等价或临界样例作为证明前提的循环。

## INTRINSIC 的三条主结果

1. 连续可调策略使用相对目标闭包中的逐点开性，再对参数空间取内部。核查 [SemiGeometry/Maximal](../StructureCompetition/SemiGeometry/Maximal.lean) 的 `robust_component`、`closed_cover`、`maximal_strategies`。每个受限策略甚至允许落在相应分支的闭包内。有限菜单下界对任意非空策略指标族成立，只有比较自适应误差时才加入输出稠密性。开性、道路连通性及覆盖闭包均在上游处理。不能只看 Intrinsic 新目录就判断原稿第一条定理是否遗漏。
2. [Presentation](../StructureCompetition/Presentation.lean) 中逐点开集和稳健开集均按开满射取逆像。`theorem2_errors` 先给有限菜单单向比较及自适应误差相同，再在分支满射时给闭输出族与所有有限菜单误差相同。连通纤维、适当开满射、覆盖映射有各自的分支满射引理。适当映射版本要求上方分支开，可以由局部连通性解决。这里的依据是半代数源可局部道路连通，而非任意拓扑源都具此性质。仅开满射的双区间例子算出了两个具体菜单的 0 和 1/2。
3. [NormRobustness](../StructureCompetition/NormRobustness.lean) 的 `theorem3_norm_robust_strict_advantage` 在有限闭正锥、原点可用、非零空间及 j≥1 下给精确双向判据。光滑范数的补充判据另需中心对称性，不能把张成条件代入所有范数的覆盖判据。可比范数的不等式通过交换范数并取倒数常数得到另一方向。[Perturbation](../StructureCompetition/Perturbation.lean) 以测试集上的双向距离函数比较推出 η+δ 界，并另有间隙和半径二截断结论。三次式反例明确列出了两个转折点、三个闭输出、零自适应误差和固定误差 1−b。

## STABLE-CORE 的量词

稳定迭代始终以原输出闭包为底空间。用 [SemiGeometry/Stabilization](../StructureCompetition/SemiGeometry/Stabilization.lean) 的维数下降结论检查稳定指标，`dimension` 采用线性投影具有非空内部的最大维数。没有把源维数误作目标维数。最大开限制的定义允许该集在源中不开放。

[ProperMinimum](../StructureCompetition/Intrinsic/ProperMinimum.lean) 先选同一高度规则和阈值 N，再对每个 k≥N、所有非空紧测试集及 j≥1 取得两种费用的真正最小值。`Presents` 要求连续、满射和半代数图表示，对参与竞争的表示没有开性或适当性要求。获胜表示额外有适当性、连通区间纤维和连续截面。[AllNorms](../StructureCompetition/Intrinsic/AllNorms.lean) 用同一个分支匹配转移不同测量范数下的两列误差。这里沿用原分支并更换输出度量。有限维范数诱导相同拓扑，故原分支可用。它本身没有另行量化所有范数对应的 `IsLeast` 费用集合。

[Coverage](../StructureCompetition/Intrinsic/Coverage.lean) 对 j<d 给一个分支的闭输出包含整个单位球面。到 d 时，对每个 1≤k<r 同时给迭代、稳定和稳健费用严格为正，r 项时同时为零。结合分支有限、闭输出及有限菜单取得性才得到精确覆盖数。允许 d=1 且 r=2，或者 d≥2 且 r≥2。源集闭、连通、半代数，投影在整个环境向量空间上线性，限制后适当且满射。

## PROPER-CORE 的条件边界

[PowerBounds](../StructureCompetition/Intrinsic/PowerBounds.lean) 和 [EmptyInterior](../StructureCompetition/Intrinsic/EmptyInterior.lean) 的指数先于族参数选取，邻域阈值可以随参数变化。前者的上估计在函数值落于 [0,1] 时适用。后者只要求纤维内部为空，将连续快速下降排除，给出相邻两项的幂不等式。[LiftingInduction](../StructureCompetition/Intrinsic/LiftingInduction.lean) 先按活跃指标个数归纳再取公共指数。原稿两种幂估计在这里是通过直接排除快速下降来证明的。未把原稿关于统一消去多项式总次数 D 的中间说法当作独立输出。

[ProperLifts](../StructureCompetition/Intrinsic/ProperLifts.lean) 的 `proper_realization` 对任意允许的 M 给出 `Realizes`。它以相对 L 的邻域像为假设，保留空 M 和非局部闭 M。[Realizes](../StructureCompetition/Intrinsic/Realizes.lean) 记录了区间纤维、零截面、沿纤维强形变收缩、正高度层的精确像、正高度开性以及中间集合的分支匹配。[Matching](../StructureCompetition/Intrinsic/Matching.lean) 要求每个分支的投影像精确等于对应分支，强于只比较闭输出。取 M 为最大开限制后，[StableProper](../StructureCompetition/Intrinsic/StableProper.lean) 给出稳健开集等于正高度层并零截面上的原稳健开集，稳定集等于 M 的整个逆像。

必须区分纤维方向的收缩和限制在正高度部分的同伦等价。收缩到零截面会离开正高度部分，不能用该收缩直接完成后者。[Traces](../StructureCompetition/Intrinsic/Traces.lean) 的 `Motion` 要求连续且图半代数，`Equivalence` 要求双向映射和两条复合同伦。[PositiveModel](../StructureCompetition/Intrinsic/PositiveModel.lean) 的 `FullModel` 将正高度、稳健开集、稳定集三条等价绑定到同一组实现参数。[BoundedProvider](../StructureCompetition/Intrinsic/BoundedProvider.lean) 的 `proper_of_bounded` 和 `full_of_bounded` 都保留剖分假设。[MarkProvider](../StructureCompetition/Intrinsic/MarkProvider.lean) 把它归约到 `CanMark (Model n)`，具体使用三个有界集合，共同标记原像空间、好集与稳健集。一般维数的该接口需由外部章节装配。在本次审查范围内，不能据零维基例宣告无条件完成。

## 附带说法与正文定理分开登记

- STABLE-CORE §1 对适当开满射还声称稳定菜单误差不变。当前可定位到稳定集逆像公式、连通纤维下的稳定费用相等、适当开满射下的稳健分支满射。未在该闭包中定位到对适当开满射直接给出稳定费用相等的独立结论。所需桥接是限制到稳定集，使用稳定集的相对局部连通性和适当性得到分支像相对闭、开，再转移菜单。
- INTRINSIC 的两个坐标轴在欧氏与最大范数上的精确间隙比较、三次扰动族对紧集逆像的统一有界性、有限群商的具体实例、末节的有限命中集表述，未在本次核对的主定理链中作为完整命题找到。三次反例中的具体菜单已求值，不能据此把统一适当性也记为已形式化。这些条目不削弱上述主定理的数学核对结果。
- 本报告只审查定理语义及其证据链，没有将原稿的每个说明性例子、所有辅助构造的原样实现、第四关独立复建合并计为通过。

## 外部重述复核

另从 Windows 上已编译的 138 个依赖对象及对应源文件出发核查两个独立重述。源文件与工作区逐一比对，记录对象散列。Lean 4.37.1 下用 `--trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false` 严格检查，独立调用官方 `replayFromImports` 重放该重述模块。两个命题各自仅依赖 propext、Classical.choice、Quot.sound。此项重放范围仅为下方重述。

- 依赖清单 SHA-256 为 `71b989ccd30e642b3c15276fb11b309110a1ad4f4dacd2b84c90c27f8123ca7a`。
- 重述源码 SHA-256 为 `6e694cec3f87967a0d79ec37b29c6a51ca3763c58086c1569a7dba89448ed90c`。

~~~lean
import StructureCompetition.Intrinsic.ProperMinimum
import StructureCompetition.Intrinsic.SharpProjection
import StructureCompetition.Intrinsic.AllNorms

namespace StructureCompetition.IntrinsicReview
open Set Topology Intrinsic RealProjection SemiGeometry

theorem proper_costs {P E Y : Type} [TopologicalSpace P] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] {e : P → E} {f : P → Y}
    (he : IsEmbedding e) (hg : Semi (fun z => z ∈ Diagram e f)) (hc : Continuous f) :
    ∃ (Q : Type) (_ : TopologicalSpace Q) (q : Q → P), Presents e q ∧ IsProperMap q ∧
      (∀ x, IsConnected (q ⁻¹' {x})) ∧ (∃ s : P → Q, Continuous s ∧ q ∘ s = id) ∧
      q '' robustLocus (f ∘ q) = stableCore f ∧
      stableCore (f ∘ q) = q ⁻¹' stableCore f ∧
      (∀ K : Set Y, ∀ j, W_R (f ∘ q) K j = W_M f K j ∧ W_M (f ∘ q) K j = W_M f K j) ∧
      (∀ K : Set Y, IsCompact K → K.Nonempty → ∀ j ≥ 1,
        IsLeast (robustCosts e f K j) (W_M f K j) ∧ IsLeast (stableCosts e f K j) (W_M f K j)) := by
  obtain ⟨ι,fi,c,N,_,go⟩ := proper_simultaneous_minimum he hg hc
  obtain ⟨good,best⟩ := go N le_rfl
  refine ⟨c.space N,inferInstance,c.project N,good.model.presentation,good.model.proper,
    good.model.connected,⟨c.base N,good.model.section_continuous,good.model.section_id⟩,
    good.image,good.core,fun K j => ⟨(good.all_menus K).1 j,(good.all_menus K).2.1 j⟩,?_⟩
  intro K hk hn j hj
  have two := best K hk hn j hj
  rw [(good.all_menus K).1 j,(good.all_menus K).2.1 j] at two
  exact ⟨two.1,two.2.1⟩

theorem late_drop {d r : ℕ} (test : d = 1 ∧ r = 2 ∨ 2 ≤ d ∧ 2 ≤ r) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
      (_ : FiniteDimensional ℝ E) (s : Set E) (π : E →ₗ[ℝ] V d),
      let f := fun p : s => π p.val
      let K := Metric.sphere (0 : V d) 1
      Semi (fun p => p ∈ s) ∧ IsClosed s ∧ IsConnected s ∧ IsProperMap f ∧ Function.Surjective f ∧
      (∀ j < d, ∃ c : ConnectedComponents (glaeserIter f j),
        K ⊆ closure (f '' (Subtype.val '' (ConnectedComponents.mk ⁻¹' {c})))) ∧
      (∀ k, 1 ≤ k → k < r → 0 < W_M f K k ∧ 0 < W_R f K k) ∧
      W_M f K r = 0 ∧ W_R f K r = 0 := by
  obtain ⟨E,g,m,h,s,p,hs,_,cl,conn,proper,surj,all,low,_,hm,hr⟩ := sharp_projection d r test
  exact ⟨E,g,m,h,s,p,hs,cl,conn,proper,surj,all,fun k hk lt => (low k hk lt).2,hm,hr⟩

#print axioms proper_costs
#print axioms late_drop
end StructureCompetition.IntrinsicReview
~~~
