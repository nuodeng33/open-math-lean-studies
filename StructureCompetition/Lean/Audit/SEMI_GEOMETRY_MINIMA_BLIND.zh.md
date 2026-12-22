# 第七章半代数维数、Glaeser 稳定与同时极小的独立第四关

对[上一批至 Maximal 的 28 源](SEMI_GEOMETRY_BLIND.zh.md) 保持原记录，本批独立核对至 `StructureCompetition.SemiGeometry.Minima` 的 43 源。基线为研究提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 中 `StructureCompetition/STABLE-CORE.md` §1，第 3–106 行，SHA-256 `5b245921b44641a36413199cb860709a4cd4aef07d255ff4a1f9df4e778806c7`。复核者独立于作者和第三关。先核原文，再取冻结源码并自行构建。

**通过范围**包括固定目标闭包上的降维与有限稳定、稳定核分支、两种菜单值的共同最小值、统一达到者及严格优势等价。下附外部检验还核对了输出同胚保持稳定核和统一表示空间，并给出稳定规则自身的严格优势等价。本复核不延伸到一般连续选择定理、无附加条件的适当映射实现或 §2 最后一次细化例子。

## 数学复核

1. [Glaeser](../StructureCompetition/StableCore/Glaeser.lean) 的 `glaeserStep f S` 保留满足 $p\in S$ 且对所有 $p$ 的邻域 $U$，$f(U\cap S)$ 是 $f(p)$ 在 $L=\overline{f(P)}$ 中相对邻域的点。每一步都使用原始 $L$。度量版本用扩展非负实数的 `infEDist` 到 $S\cap f^{-1}(y)$，故空纤维为无穷。`stableCore` 是所有到固定 $L$ 开的限制所定义的子集的并，证明了并本身满足条件，并等于细化操作的最大不动点。$R_f\subseteq M\subseteq O_f$，不预设 $M$ 在 $P$ 中开。
2. [Dimension](../StructureCompetition/SemiGeometry/Dimension.lean) 的维数取实线性映射到 $\mathbb R^k$ 后像有非空内部的最大 $k$。用环境维数控制上确界，非空时包括 $k=0$ 且最大值可取到。[Drop](../StructureCompetition/SemiGeometry/Drop.lean) 对半代数非空子集证明相对无内点导致严格降维。空集通过单独分支处理，不以“维数为负”推断。对非空半代数集，闭包保持维数。
3. 用 $B_i=f(P_i\setminus P_{i+1})$。[Failure](../StructureCompetition/SemiGeometry/Failure.lean) 在第一次证明 $B_0$ 对 $L$ 无相对内点。后续用 $B_{i+1}\subseteq\overline{B_i}$，在该闭包上作局部提升，再与其外由上一步提供的提升合并。[Stabilization](../StructureCompetition/SemiGeometry/Stabilization.lean) 对两次坏像均非空的情形证明 $\dim B_{i+1}<\dim B_i$。若坏像为空则永久稳定。因此令 $k=\dim L$，有 $P_{k+1}=P_k=M$，包括 $k=0$。由半代数性得 $M$ 的分支有限，在 $M$ 中相对开且道路连通。闭输出覆盖全体 $L$。
4. [Presentations](../StructureCompetition/SemiGeometry/Presentations.lean) 的 `Presents e q` 要求 $q:Q\to P$ 连续、满射，存在 $Q$ 到某个有限维实坐标空间的拓扑嵌入，使 $e\circ q$ 在该表示中有半代数图。`presents_of_graph` 接受任意有限维实赋范空间中的表示。没有对一般 $q$ 另加开性、适当性、连通纤维或截面要求。`diagram_comp` 通过嵌入单射性与量词消去得到复合图。外部 `arbitrary` 从未打包的图假设重建两边下界，$Q$ 可在任意宇宙。
5. [CoreEquivalence](../StructureCompetition/StableCore/CoreEquivalence.lean) 证明上层到 $L$ 开的限制经 $q$ 映入 $M$，每一分支只落入下层一个分支。由此稳健和稳定两种上层菜单都不优于下层稳定菜单。`presentation_adaptive` 对两种规则直接比较无穷菜单值与下层到总闭输出的误差。没有预设任意一族最小值可取。
6. [Realization](../StructureCompetition/SemiGeometry/Realization.lean) 证明 $Q=(P\times\{0\})\cup(M\times(0,1])$ 及其投影是合格的半代数表示。投影有零截面，纤维为单点或区间。正高度部分使用开限制与乘积投影。[Minima](../StructureCompetition/SemiGeometry/Minima.lean) 的 `simultaneous_minimum` 在固定 $P,f$ 后给出一个投影，对所有非空紧测试集及每个正菜单数同时取得两种最小值。`IsLeast` 包含属于成本集和下界两部分。`robustCosts`、`stableCosts` 枚举与 $P$ 同宇宙的表示，实际达到者就在该宇宙。下界本身没有这一限制。
7. 统一表示只依赖目标的拓扑。外部 `transported` 对任意目标同胚证明每步细化、稳定核及所用的 $Q$ 不变。由有限维上各范数诱导相同拓扑，可沿恒等同胚使用相同 $Q$、投影和截面。误差数值仍按各自范数计算。源码 `strict_iff` 证明每一种稳健表示均有严格优势，当且仅当下层稳定误差严格超过目标自适应误差。外部 `stable_strict` 以同一达到者证明稳定表示的对应命题，从而检查严格性没有在取极小时退化。

## 独立执行

依[前一份记录](SEMI_GEOMETRY_BLIND.zh.md) 的环境和命令，在另一空目录单线程冷编译全部 69 源。固定 Lean 4.37.1 `6be762c4573d467cf3159beda61a8e74cc269a36`、mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`，重新核对九个依赖提交与已跟踪文件状态。`--trust=0`、警告即错、禁用两种自动隐式参数及源码禁用构造检查均通过。旧 50 模块的 150 个对象逐件与前一次独立重放对象吻合，重新核对这 50 件的重放日志。新增 15 个 SemiGeometry 模块及 `NormRobustness`、`Presentation`、`StableCore.Glaeser`、`StableCore.CoreEquivalence` 四个导入模块逐件 `leanchecker -v` 重放，核对完整名字及对象摘要。

依导入图自行生成 `import all` 检查器，遍历常量并逐名比对 `collectAxioms` 和 `#print axioms`。按模块、行号、名称匹配源码具名证明，再从只导入 `Minima` 的文件直接打印全部名字。原 495 条常量记录无变化。下表三公理为 `propext`、`Classical.choice`、`Quot.sound`。

|范围|常量|定理常量|具名|三公理|仅 propext|propext、Quot.sound|无公理|
|---|---:|---:|---:|---:|---:|---:|---:|
|本批 15|72|62|58|69|0|1|2|
|本批含四个导入项 19|336|270|167|282|49|2|3|
|SemiGeometry 43|264|207|171|233|8|3|20|
|入口闭包 69|831|652|454|737|65|6|23|

454 条具名证明中，`Covered.map` 无公理，`diagram_image`、`restricted_image` 和 `range_comp_of_surjective` 仅用 `propext`、`Quot.sound`，其余 450 条依赖三项。另测的七个外部重述不计入上表，已严格编译、公理打印和模块重放。

|对象|SHA-256|
|---|---|
|43 文件按文件名排序的 `sha256sum` 行|`6b3b2073c22b67a7f9f1f83bcef473cf048a2dc28833c124f5b6c1c98b004cc3`|
|新增 15 文件同格式清单|`d53ec1c59344514e8d216623c3a0690b063e7bfa459dde0e4573994c7a886022`|
|43 模块名到源码摘要的映射|`1eb4d0eeaa9820f0db201a5ab894dbb77020703a4e3dab9699172b2a9a00135b`|
|69 模块同格式映射|`1617b0f4ea08aee7df857c16057ea3663f5406e08b5829d3055079597b65386d`|
|全量审计文件|`c541c551e5da5a1252336037158cdc09ee43fd3b00b73f552eee2d95e5540090`|
|全量审计输出|`ce6b049938b5f4ae03a7e8544f8caf061bf022cb10877df01b1f4314b2869d4f`|
|直接打印 454 个名字的文件|`019eb4b120df774d0b424db683f3b66288565437be88a0a93858dd82b429c3c1`|
|直接打印结果|`a727ae546d3bac8ae094e08c3b7a508efe331407c054c5818e6961eed0c3f334`|
|新增 19 条 `replaying 完整模块名` 排序行|`0fe39b08bbd1781c66ac4417d574596829991576496a621eb97a271e06e52edd`|
|合并 69 条同格式记录|`cba4a41aba0e0435619ca160b0af57fdb17fad2c225d53594dc663a124754990`|
|下附 `ExternalMinima.lean`|`b5da12421701fabdb49ed7d8a8c6b9e466bafba17c29b1461af14b7e1941b2d9`|
|外部打印结果|`2833b96fa1a84c88ff015e97a7193b02186836c13f587ac32e61d49cc7b1cc03`|
|外部重放结果|`7001569d9184807ab1f1bf155e1b7805eb8c9dfdb7103b897a323ff5eeaac0ef`|

映射以完整模块名为键，用排序紧凑 JSON，无尾换行。源码、排序行与下附文本均用 UTF-8、LF。外部检查可保存为 `ExternalMinima.lean` 独立严格编译，再运行 `leanchecker -v ExternalMinima`。

```lean
module

public import StructureCompetition.SemiGeometry.Minima

public section
namespace MinimaReview
open StructureCompetition StructureCompetition.RealProjection StructureCompetition.SemiGeometry
open Topology Set Filter
universe u
variable {P : Type u} [TopologicalSpace P]

theorem transported {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (g : P → X) (a : X ≃ₜ Y) :
    stableCore (a ∘ g) = stableCore g ∧ universalSpace (a ∘ g) = universalSpace g := by
  have same (S : Set P) : glaeserStep (a ∘ g) S = glaeserStep g S := by
    ext p
    rw [mem_glaeserStep_iff,mem_glaeserStep_iff]
    refine and_congr_right' (forall_congr' fun U => forall_congr' fun _ => ?_)
    rw [Set.image_comp,Set.range_comp,←a.image_closure,Function.comp_apply,
      ←a.isEmbedding.map_nhdsWithin_eq,Filter.mem_map,Set.preimage_image_eq _ a.injective]
  have eq : stableCore (a ∘ g) = stableCore g := by
    rw [stableCore_eq_gfp,stableCore_eq_gfp]
    exact congrArg OrderHom.gfp (show glaeserStepHom (a ∘ g)=glaeserStepHom g from
      OrderHom.ext _ _ (funext same))
  exact ⟨eq,by rw [universalSpace,universalSpace,eq]⟩

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {f : P → F} {e : P → E}

variable (he : IsEmbedding e) (hf : Continuous f)
  (hg : Semi (fun z : F × E => ∃ p, (f p,e p)=z))

include he hg in
theorem drop (i : ℕ)
    (h : (f '' (glaeserIter f i \ glaeserIter f (i+1))).Nonempty)
    (h' : (f '' (glaeserIter f (i+1) \ glaeserIter f (i+2))).Nonempty) :
    dimension (f '' (glaeserIter f (i+1) \ glaeserIter f (i+2))) <
      dimension (f '' (glaeserIter f i \ glaeserIter f (i+1))) :=
  later_drop he hg i h h'

include he hg in
theorem stabilized :
    let k := dimension (closure (range f))
    glaeserIter f (k+1)=glaeserIter f k ∧
    (∀ S, IsOpenMap (restrictToTarget f S) → S ⊆ glaeserIter f k) ∧
    IsOpenMap (restrictToTarget f (glaeserIter f k)) ∧
    Finite (ConnectedComponents (glaeserIter f k)) := by
  obtain ⟨stop,eq⟩ := stabilization he hg
  refine ⟨stop,?_,?_,?_⟩
  · exact fun _ h => subset_glaeserIter_of_isOpenMap f h _
  · rw [←eq]
    exact isOpenMap_restrictToTarget_stableCore f
  rw [←eq]
  exact stable_finite he hg

variable [Nonempty P] {K : Set F} {j : ℕ}

include he hf hg in
theorem arbitrary {Q : Type*} [TopologicalSpace Q] {q : Q → P} (hq : Continuous q)
    (hs : Function.Surjective q) {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [FiniteDimensional ℝ G] {a : Q → G} (ha : IsEmbedding a)
    (graph : Semi (fun z : E × G => ∃ x, (e (q x),a x)=z))
    (hk : IsCompact K) (hn : K.Nonempty) (hj : 1≤j) :
    W_M f K j ≤ W_R (f ∘ q) K j ∧ W_M f K j ≤ W_M (f ∘ q) K j ∧
      W_inf_R (f ∘ q) K = W_inf_target f K ∧ W_inf_M (f ∘ q) K = W_inf_target f K := by
  have present : Presents e q := presents_of_graph hq hs ha graph
  have cmp := presentation_lower he hg hf present hk hn hj
  exact ⟨cmp.1,cmp.2,presentation_adaptive he hg hf present K⟩

include he hf hg in
theorem realizes :
    ∃ (Q : Type u) (_ : TopologicalSpace Q) (q : Q → P) (s : P → Q),
    Presents e q ∧ (∀ p, IsConnected (q ⁻¹' {p})) ∧ Continuous s ∧ q ∘ s = id ∧
    ∀ K : Set F, IsCompact K → K.Nonempty → ∀ j : ℕ, 1≤j →
      W_R (f ∘ q) K j=W_M f K j ∧ W_M (f ∘ q) K j=W_M f K j ∧
      IsLeast (robustCosts e f K j) (W_M f K j) ∧ IsLeast (stableCosts e f K j) (W_M f K j) := by
  obtain ⟨hq,fib,sec,all⟩ := simultaneous_minimum he hf hg
  exact ⟨universalSpace f,inferInstance,universalProj f,universalSection f,
    hq,fib,sec.1,sec.2,all⟩

include he hf hg in
theorem strict (hk : IsCompact K) (hn : K.Nonempty) (hj : 1≤j) :
    (∀ (Q : Type u) [TopologicalSpace Q] (q : Q → P), Presents e q →
      W_inf_R (f ∘ q) K < W_R (f ∘ q) K j) ↔ W_inf_target f K < W_M f K j :=
  strict_iff he hf hg hk hn hj

include he hf hg in
theorem stable_strict (hk : IsCompact K) (hn : K.Nonempty) (hj : 1≤j) :
    (∀ (Q : Type u) [TopologicalSpace Q] (q : Q → P), Presents e q →
      W_inf_M (f ∘ q) K < W_M (f ∘ q) K j) ↔ W_inf_target f K < W_M f K j := by
  constructor
  · intro all
    obtain ⟨hq,_,_,cost⟩ := simultaneous_minimum he hf hg
    have hit := all _ _ hq
    rwa [(presentation_adaptive he hg hf hq K).2,(cost K hk hn j hj).2.1] at hit
  intro low Q _ q hq
  rw [(presentation_adaptive he hg hf hq K).2]
  exact low.trans_le (presentation_lower he hg hf hq hk hn hj).2

end MinimaReview

#print axioms MinimaReview.transported
#print axioms MinimaReview.drop
#print axioms MinimaReview.stabilized
#print axioms MinimaReview.arbitrary
#print axioms MinimaReview.realizes
#print axioms MinimaReview.strict
#print axioms MinimaReview.stable_strict
```
