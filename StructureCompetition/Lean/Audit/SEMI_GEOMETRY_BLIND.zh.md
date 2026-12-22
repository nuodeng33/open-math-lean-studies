# 第七章半代数几何至极大策略的独立第四关

依据固定研究提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 [INTRINSIC.md](../../INTRINSIC.md) §2 第 42–96 行先重建命题，再取源码复核。原稿 SHA-256 为 `67ac499b9028c054fe446403edf8af1d7c32487dfe17e4a3d8e46be0e30919d2`。复核者独立于作者及第三关。本次两个入口均通过。

- `SemiGeometry.Components` 的 19 源证明任意半代数子集局部道路连通和连通分支有限，含嵌入表示的传递。
- `SemiGeometry.Maximal` 的 28 源连同导入项证明**完整定理 1**。稳健开映射部分有有限个非空、开、道路连通的分支，分支的闭输出覆盖总闭输出。每个正整数菜单的误差比较及稠密时的优势比较对任意非空指标类型成立，允许无限多策略。

这是独立模型复验。范围不含 §2 定理 2、后续范数扰动、半代数维数或 Glaeser 结果，也不把一般 Hardt 平凡化定理记作已形式化。

## 命题和证明核对

1. [Functions](../StructureCompetition/RealProjection/Functions.lean) 由实常数、实线性泛函、加法和乘法生成多项式函数。[Predicates](../StructureCompetition/RealProjection/Predicates.lean) 的 `Semi` 要求有限个多项式的符号决定真值。数据空间 $P$ 通过 `IsEmbedding e` 置于有限维实赋范空间 $E$ 中。输出 $F$ 也为有限维实赋范空间。图为 $\{(f(p),e(p))\mid p\in P\}$，输出坐标在前。`semi_parameter` 从图的半代数性推出参数像的半代数性。辅助多项式邻域基不要求给定范数半代数，参数空间无须有界或紧。
2. [SemiGeometry.Components](../StructureCompetition/SemiGeometry/Components.lean) 的 `finite_on_paths` 用有限个道路连通片覆盖，保证沿道路不变的函数只有有限多个值。[Curve](../StructureCompetition/SemiGeometry/Curve.lean) 从每个闭包点作一条正时间立即进入集合的连续弧。[LocalPaths](../StructureCompetition/SemiGeometry/LocalPaths.lean) 进而在给定相对邻域内构造足够小的可达邻域。`finite_components` 和 `finite_embedded` 因而没有额外的局部道路连通假设。下方 `path_components` 直接核对同分支当且仅当可道路连接。
3. [OpenLocus](../StructureCompetition/OpenLocus.lean) 的逐点条件是对每个邻域 $U$，$f(U)$ 在 $L=\overline{f(P)}$ 的相对拓扑中是 $f(p)$ 的邻域。稳健部分 $R_f$ 为该点集在 $P$ 内的内部。`graph_open_iff` 双向还原相对邻域定义。[OpenTest](../StructureCompetition/SemiGeometry/OpenTest.lean) 和 [Loci](../StructureCompetition/SemiGeometry/Loci.lean) 将其变成有限维量词，并证明两个点集的嵌入像均为半代数。没有将相对开放改成对环境 $F$ 的开放或秩满判据。
4. [Generic](../StructureCompetition/SemiGeometry/Generic.lean) 用有限片上的相对开投影和符号局部稳定性证明 `generic_lifting`。任一与 $L$ 相交的开集内有仍与 $L$ 相交的开子集，使其中每个目标点上所有现有纤维点都满足邻域提升条件。这里不能把闭包中新添的点当成已有原像。[Dense](../StructureCompetition/SemiGeometry/Dense.lean) 的 `dense_robust` 再次使用闭包定义取得实际原像。连续性使开子集的逆像成为参数邻域，于是 $\overline{f(R_f)}=L$。在分支有限后交换闭包与有限并，得到 $\bigcup_C\overline{f(C)}=L$，允许目标由逃向无穷的参数列逼近。
5. [Basic](../StructureCompetition/Basic.lean) 逐策略取到闭输出集的距离，有限非空菜单取逐点最小值，在非空紧测试集上取上确界，再按基数不超过 $j$ 的非空菜单取下确界。$W_\infty$ 直接使用全族输出并集的闭包。比较要求 $j\ge1$，没有假设最优菜单预先取到。
6. [Maximal](../StructureCompetition/SemiGeometry/Maximal.lean) 的 `maximal_strategies` 允许每个非空策略落在一个分支的闭包内。由连续性，其闭输出仍含于对应分支的闭输出。[Components](../StructureCompetition/Components.lean) 因此可将菜单逐成员放大，重复项可合并，基数不增加。外部 `confined` 从同策略内任两点可在 $R_f$ 中相连直接推出分支包含，道路无需留在该策略子集内。`maximal` 把这一步接到原稿的任意菜单和 $\Gamma=W_1-W_\infty$ 比较。
7. 密度假设只出现在 $W_\infty$ 相同及优势下界中。源码还比较所有 $j\ge1$ 的 $W_j-W_\infty$。`attainability` 核对分支族本身非空、各成员非空且开、道路连通、具有所需稠密性和闭覆盖。用该族本身作被比较族，全体不等式两边相同。未要求有全域连续逆或保持输出不变的变形。

## 独立复验记录

两次各取空目录，仅复制递归导入闭包和三份工程配置。第一入口包括 19 个半代数几何模块与 17 个 RealProjection 模块。第二入口新增 9 个半代数几何模块以及 `Basic`、`Components`、`FiniteCover`、`MenuError`、`OpenLocus`。两次独立拓扑排序，分别从源编译 36 和 50 个模块。Lean 4.37.1 提交 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib 提交 `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`，`lake-manifest.json` SHA-256 `73f3652fd83cfbc77796adecb06d33d43b0cde2ef36cb9beff2ea9d7515b59c4`。九个依赖逐一核对提交及已跟踪文件状态。`LEAN_PATH` 只用各自新目录、第三方构建及 Lean 库。逐文件用 `LEAN_NUM_THREADS=1 lean --trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -Dformat.width=1000000 -o "$obj" "$src"`。

源码禁用构造扫描无命中。逐条执行 `leanchecker -v 完整模块名` 并核对名字。第二次冷构建的 108 个原对象与第一次相同，保留第一批 36 个重放记录，对新增 14 个各做重放。核对重放前后对象摘要映射不变。生成 `import all` 审计文件，遍历模块常量，对每条核对 `collectAxioms` 与 `#print axioms`。按文件、行号、名字核对每条具名证明，并从两个单入口分别直接打印 205 和 287 项。

|范围|常量|定理常量|源码具名|三公理|仅 propext|propext、Quot.sound|无公理|
|---|---:|---:|---:|---:|---:|---:|---:|
|SemiGeometry 19|146|107|79|123|6|1|16|
|SemiGeometry 28|192|145|113|164|8|2|18|
|RealProjection 17|227|177|126|218|6|1|2|
|其余上游 5|76|60|48|73|2|1|0|
|第一入口 36|373|284|205|341|12|2|18|
|第二入口 50|495|382|287|455|16|4|20|

两个入口有包含关系，不能相加。三公理是 `propext`、`Classical.choice`、`Quot.sound`。第二入口的 287 条具名证明中 `Covered.map` 无公理，`diagram_image` 依赖 `propext` 与 `Quot.sound`，其余 285 条依赖三项。第一入口所有 373 条常量的模块、行号、定理标志、名字和公理列表均与第二入口相符。

|对象|SHA-256|
|---|---|
|19 个 SemiGeometry 模块到源码摘要的映射|`827ff353af244b2e510d2a968bd7e63d6a685d825c759b175ebeda099a164472`|
|28 个 SemiGeometry 模块的同格式映射|`65ad17c528b624535e29930e5da04a072c139f647e20b9aed1f141b6cc4bcf6b`|
|第一入口全部 36 源|`601bd7e93578227fae8e29e39ee048b57be38525c1109b47ef2151d15189185d`|
|第二入口全部 50 源|`27fee23b5d973fce0aa9c3b9a8e36ab12fcc61ef9e07594ce0670298bc7cce11`|
|第一入口全量公理审计输出|`f4cad0de5816d867abe5f5923ea206d1072445691935179a19ceec9322457357`|
|第二入口全量公理审计输出|`be9f354747c58a962def0a01f90d4b7b7fe73bfd39bbb4a7c2142c92aa5ead8e`|
|直接打印 205 个名字的结果|`5c47e9f466b65777b813ccbbece2ef125a1b355d3e78b9f77b0b9090eb4b49c3`|
|直接打印 287 个名字的结果|`648acdbc56fba9d94e15f2c541e51161067108ff954c5a1dcba6cc87ca4e345e`|
|第一入口 36 条 `replaying 完整模块名` 排序行|`09bd4a2290df860c87c9871ec7c00868ed77bf6f1122da465b6e85d6cea2bd75`|
|新增 14 条重放排序行|`dd15bee6f8baa3cd63f2dfd50a8ecd89e8f8aca05aac9e55af1c8fa8a48ac32a`|
|合并 50 条重放排序行|`dfa39b15873580504b83b01b5d985cdb539162cc9256ff14f9d287dd5ae94842`|
|第一次外部重述 `ExternalComponents.lean`|`7e9d4f30780a1bcb5f227a7d083e47873f47a923c0f01624d2dbf4b70fde3cde`|
|第二次外部重述 `ExternalStrategies.lean`|`5a171a141ab60e0d549be4e414f91ca4f4b041433348181e77a2e771b1273921`|
|第二次外部检验公理输出|`efc6ce88cdd06977a11b603897d47c703579059086afbdfa3ed0639421c2cf56`|
|第二次外部检验重放输出|`7812fa52be2884d0979a4140ebcf708de847ebe1ea5ecc89a241f56d60853d15`|

映射以完整模块名为键，以 LF 源码的 SHA-256 为值，紧凑 JSON 按键排序，无尾换行。重放行按模块名字节序排列，LF 结行。下附第二次外部检验原文。第一次只导入 `StructureCompetition.SemiGeometry.Components`，命名空间 `ComponentsReview`，仅保留 `path_components` 与对应的公理打印。两次外部检验均经独立严格编译、打印与模块重放，未计入表内。

```lean
module

public import StructureCompetition.SemiGeometry.Maximal

public section
namespace MaximalReview
open StructureCompetition StructureCompetition.RealProjection StructureCompetition.SemiGeometry
open Topology Set Filter
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {P : Type*} [TopologicalSpace P] {f : P → F} {e : P → E}

theorem path_components (S : Set E) (h : Semi (fun z => z ∈ S)) :
    Finite (ConnectedComponents S) ∧ LocallyPathConnectedSpace S ∧
      ∀ x y : S, ConnectedComponents.mk x = ConnectedComponents.mk y ↔ Joined x y := by
  let _ := locally_path_connected h
  exact ⟨finite_components h,inferInstance,fun x y =>
    ConnectedComponents.coe_eq_coe.trans (connectedComponent_eq_iff_joined x y)⟩

variable (he : IsEmbedding e) (hf : Continuous f)
  (hg : Semi (fun z : F × E => ∃ p, (f p,e p) = z))

include he hg in
theorem relative_locus :
    Semi (fun x => x ∈ e '' {p | ∀ U ∈ 𝓝 p, f '' U ∈ 𝓝[closure (range f)] (f p)}) ∧
    Semi (fun x => x ∈ e '' interior
      {p | ∀ U ∈ 𝓝 p, f '' U ∈ 𝓝[closure (range f)] (f p)}) :=
  ⟨semi_open_locus he hg,semi_robust he hg⟩

include he hf hg in
theorem cover [Nonempty P] :
    Finite (ConnectedComponents (robustLocus f)) ∧
    Nonempty (ConnectedComponents (robustLocus f)) ∧
    (∀ c, (componentSet f c).Nonempty ∧ IsOpen (componentSet f c) ∧
      IsPathConnected (componentSet f c)) ∧
    closure (f '' robustLocus f) = closure (range f) ∧
    (⋃ c, closure (f '' componentSet f c)) = closure (range f) := by
  obtain ⟨a,b,c,_,d⟩ := attainability he hf hg
  exact ⟨a,b,c,dense_robust he hf hg,d⟩

include he hg in
theorem confined {A : Set P} (ha : A.Nonempty) (sub : A ⊆ robustLocus f)
    (join : ∀ x ∈ A, ∀ y ∈ A, JoinedIn (robustLocus f) x y) :
    ∃ c, A ⊆ componentSet f c := by
  let g : robustLocus f → E := fun z => e z.val
  have emb : IsEmbedding g := he.comp IsEmbedding.subtypeVal
  have semi : Semi (fun z => z ∈ range g) := by
    have h := semi_robust he hg
    rw [image_eq_range] at h
    exact h
  let _ := locally_path_connected semi
  let _ := emb.toHomeomorph.symm.locallyPathConnectedSpace
  obtain ⟨a,h⟩ := ha
  refine ⟨ConnectedComponents.mk ⟨a,sub h⟩,fun x hx => ⟨sub hx,?_⟩⟩
  exact ConnectedComponents.coe_eq_coe.mpr ((connectedComponent_eq_iff_joined _ _).mpr
    ((joinedIn_iff_joined (sub hx) (sub h)).mp (join _ hx _ h)))

include he hf hg in
theorem maximal [Nonempty P] {K : Set F} (compact : IsCompact K) (ne : K.Nonempty)
    {ι : Type*} [Nonempty ι] (A : ι → Set P) (ha : ∀ i, (A i).Nonempty)
    (sub : ∀ i, A i ⊆ robustLocus f)
    (join : ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, JoinedIn (robustLocus f) x y) :
    (∀ j ≥ 1, W (fun c => f '' componentSet f c) K j ≤ W (fun i => f '' A i) K j) ∧
    (closure (⋃ i, f '' A i) = closure (range f) →
      W_inf (fun i => f '' A i) K = W_inf (fun c => f '' componentSet f c) K ∧
      Gamma (fun c => f '' componentSet f c) K ≤ Gamma (fun i => f '' A i) K) := by
  have stays (i : ι) : ∃ c, A i ⊆ closure (componentSet f c) := by
    obtain ⟨c,h⟩ := confined he hg (ha i) (sub i) (join i)
    exact ⟨c,h.trans subset_closure⟩
  obtain ⟨fixed,adapt⟩ := maximal_strategies he hf hg compact ne A ha stays
  exact ⟨fixed,fun dense => ⟨(adapt dense).1,(adapt dense).2 1 le_rfl⟩⟩

end MaximalReview

#print axioms MaximalReview.path_components
#print axioms MaximalReview.relative_locus
#print axioms MaximalReview.cover
#print axioms MaximalReview.confined
#print axioms MaximalReview.maximal
```
