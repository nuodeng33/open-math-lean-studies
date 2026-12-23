# 第七章　内在竞态的证明入口

给定有效参数空间 $P$、到有限维实空间的嵌入 $e$ 和连续映射 $f$，只要求图 $\{(f(p),e(p)):p\in P\}$ 半代数。下表列出从原始数据开始的入口。声明均在 `StructureCompetition` 下。研究底本统一取 [9cb44924](https://github.com/nuodeng33/open-math-lean-studies/tree/9cb4492429ef0e7cd4545874d4c7b2ac36c991f2/StructureCompetition)。

## 结论与原文

|原稿|证明内容|Lean 入口|
|---|---|---|
|INTRINSIC §1|有限菜单误差收敛、达到与反例、覆盖判据和私人点|[MenuError](../StructureCompetition/MenuError.lean)、[FiniteCover](../StructureCompetition/FiniteCover.lean)|
|INTRINSIC §2 定理 1|非空源上的稳健分量有限、开、道路连通，闭输出覆盖；所有相容细分的有限菜单下界|[attainability 和 maximal_strategies](../StructureCompetition/SemiGeometry/Maximal.lean)|
|INTRINSIC §2 定理 2|开满射的开点与稳健域、分量和误差；连通纤维、适当、覆盖三种情形|[open_presentation](../StructureCompetition/Intrinsic/OpenPresentation.lean)、[商与被动参数](INTRINSIC_ENDPOINTS.zh.md)|
|INTRINSIC §§3–4|全范数判据、光滑范数、扰动界、有限模式与命中集|[NormRobustness](../StructureCompetition/NormRobustness.lean)、[Perturbation](../StructureCompetition/Perturbation.lean)、[Hitting](../StructureCompetition/Intrinsic/Hitting.lean)|
|STABLE-CORE §1|固定闭像的纤维距离判据、逐次坏像降维、稳定与最大性|[glaeser_distance](../StructureCompetition/Triangulation/GlaeserDistance.lean)、[stabilization](../StructureCompetition/SemiGeometry/Stabilization.lean)、[稳定核](../StructureCompetition/StableCore/Glaeser.lean)|
|STABLE-CORE §1 定理 1|同一适当表示同时实现两种最小值，覆盖所有正菜单大小和非空紧测试集|[proper_minimum_and_homotopies](../StructureCompetition/Triangulation/ProperRealization.lean)、[全范数](../StructureCompetition/Intrinsic/AllNorms.lean)|
|STABLE-CORE §2 定理 2|最后一次细化的覆盖数跳变，包含一维二分支边界|[sharp_count](../StructureCompetition/Triangulation/SharpCount.lean)|
|PROPER-CORE §1|空内部纤维的统一次数非零消去多项式和两种统一幂估计|[uniform_vanishing](../StructureCompetition/Triangulation/UniformVanishing.lean)、[PowerBounds](../StructureCompetition/Intrinsic/PowerBounds.lean)|
|PROPER-CORE §§2–4|任意开放限制的紧区间纤维实现、一般剖分、最大开放限制上的三种半代数同伦等价|[proper_realization](../StructureCompetition/Triangulation/ProperRealization.lean)、[canMark](../StructureCompetition/Triangulation/Induction.lean)、[proper_fixed_target](../StructureCompetition/Triangulation/FixedTarget.lean)|

## 为什么要区分两个目标

记 $C=\overline{f(P)}$，固定闭半代数目标 $L\supseteq C$。令

$$
A=f^{-1}\!\left(Y\setminus\overline{L\setminus C}\right).
$$

任何到 $L$ 的开放限制都落在 $A$ 上。在 $A$ 上，目标 $C$ 与 $L$ 给出的相对邻域相同。因此稳健域和最大开放限制分别是 $R_L=R_C\cap A$ 与 $M_L=M_C\cap A$。例如，将常值函数视为到整个实线的映射，最大开放限制为空；改用单点像作为目标，最大开放限制是全域。

[RelativeLoci](../StructureCompetition/Triangulation/RelativeLoci.lean) 证明两式，[RelativeSemi](../StructureCompetition/Triangulation/RelativeSemi.lean) 推出两集合的半代数性。`proper_fixed_target` 自动构造 $M_L$，`proper_largest` 接受已满足最大性的集合。二者都不用另给剖分、同伦、半代数标记或局部闭性假设。正层 $Q^+$、上层稳健域和上层最大开放限制通过同一个投影与 $M_L$ 半代数同伦等价，分量逐一对应且实际输出集相等。菜单最小值按 STABLE-CORE 的约定使用 $L=C$。

## 检验量词的例子

- [最后一次细化](INTRINSIC_SHARPNESS.zh.md) 在 $d\ge2,r\ge2$ 或 $(d,r)=(1,2)$ 时给出一个适当的满线性投影。每步 $j<d$ 只需一个分量的闭像；第 $d$ 步、稳定规则及稳健规则都恰需 $r$ 个不同闭像。最小菜单的每个成员都有相对该菜单的私人点。[三个极大成员的例子](INTRINSIC_EXAMPLES.zh.md) 则允许删去任何一个仍覆盖。
- 两条开半线的不交并到实线是开满射。在同一个二点测试集上，[真实稳健分量](../StructureCompetition/IntrinsicExamples/Main.lean) 的固定误差从 $0$ 增至 $1/2$，双项和自适应误差仍为 $0$。
- [同一对坐标轴](../StructureCompetition/Intrinsic/PlaneGaps.lean) 在欧氏范数与最大范数下的差分别为 $1-1/\sqrt 2$ 和 $0$。[三次扰动](INTRINSIC_ENDPOINTS.zh.md) 在 $0<a<1$ 时的固定误差为 $1-2(\sqrt{a/3})^3$，并给出逆像的一致紧控制。

## 验收和复现

[剖分及主定理](PROPER_REALIZATION.zh.md)、[固定目标](PROPER_RELATIVE.zh.md)、[几何基础](SEMI_GEOMETRY.zh.md) 分别说明证明路线。对应独立审查见[稳定核](INTRINSIC_CORE_REFEREE.zh.md)、[一般剖分](TRIANGULATION_REFEREE.zh.md)及[固定目标与例子](CHAPTER7_SUPPLEMENT_REFEREE.zh.md)。按提交批次保留早期记录，文中待补的接口以本页所列最终定理为准。

五个新增源码目录共有 191 个模块、620 个具名公理打印目标。连同实投影、半代数几何、稳定核、公共基础和八个公理入口，核验闭包覆盖 283 个模块、982 项公理打印和 2,549 个声明，其中 1,829 个为定理常量。早期 `Audit.Axioms` 另有 39 项，导入整个主工程，未计入这 982 项。具名打印、定理常量和数学结论的数量含义不同。

[独立增补审读](CHAPTER7_SUPPLEMENT_REFEREE.zh.md) 复核了任意闭目标、次数界及例子。[独立盲验](CHAPTER7_BLIND.zh.md) 对相同 283 个模块全部从头编译和重放，单独提取了 1,162 个命名定理及引理，包含上述 982 项。四份[外部重述](CHAPTER7_BLIND_CHECKS.zh.md) 在独立环境编译通过。[独立机器账本](../../../Monograph/Audit/Chapter7/independent.json) 使用最终源码的逐文件摘要。全部 2,549 个声明的公理集合已和主账本逐模块核对一致。

在仓库根目录核对已提交的记录。

```sh
python3 -IB Monograph/verify_snapshot.py HEAD
python3 -IB Monograph/Audit/Chapter7/check.py HEAD
```

在同一提交的干净工作树下重建。下列命令首先构建本章入口，最后一行执行主工程的全部严格检查和导入重放。

```sh
cd StructureCompetition/Lean
lake build Audit.AxiomsIntrinsic Audit.AxiomsIntrinsicExamples Audit.AxiomsProjectionAxis Audit.AxiomsProjectionBands Audit.AxiomsTriangulation Audit.AxiomsRealProjection Audit.AxiomsSemiGeometry Audit.AxiomsStableCore
python3 -X utf8 -IBu verify.py --jobs 2 --replay --replay-batch 8 --report chapter-audit.local.json
```
