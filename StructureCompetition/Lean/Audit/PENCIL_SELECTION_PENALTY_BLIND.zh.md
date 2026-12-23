# 第十章双读出距离与七门目标罚项的独立第四关

先从研究提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 `MultiplicationBudget/general-degree/` 提取量词，核对 `PAIR-OBSTRUCTION.md` 第 5 至 6 节、`SEVEN-FLAG.md` 第 1 节和 `SEVEN-COMPETITION.md` 第 1 节的例外集问题。三稿 SHA-256 依次为 `1cdde8e0684b1dc0ccdcc68c63e8328d4c4bfd2ba4b3e573cacaa5104633f12d`、`71583ad0e898f38c7b5cc959fa953db2ec577246aa661282da79bd0311a0d7bc`、`5427e3988f11e692f0f03a5e707794492ea12cff67b8c8dfa51bde5c80ea4d2b`。冻结点为 [FiniteCover](../StructureCompetition/PencilSelection/FiniteCover.lean) 和 [GuardedSphere](../StructureCompetition/PencilSelection/GuardedSphere.lean) 的并闭包。沿用此前独立核验的 150 个本包模块，数学复核集中于新增的 86 个本包模块及新增上游。复核独立于作者与第三关。

**结论**　原稿式 (8)、(9)、(10) 和带非退化条件的真实图表在单位球面几乎处处的结论通过。对局部读出修正，证明改用显式线性回缩。对精确弱解不存在的目标，罚项取一。此批没有据此推出所有 44 次目标都有弱解，也未给出正误差时图表误差对全误差的统一线性上界。七门的精确边界判定不在本次核验范围内。

## 变量、次序及适用域

1. [RawPencil](../StructureCompetition/PencilSelection/RawPencil.lean) 允许两个非零实标量和同一个平移。标准对首一且次数恰为 24、20，两个向量各在同一旧空间 $V$ 的乘积张成空间 $V^2$。旧读出 $z$ 在相应平移后的 $V$ 中。[OrdinaryGuard](../StructureCompetition/PencilSelection/OrdinaryGuard.lean) 的四个检验分别是两项高位比值、$\chi$ 和混合行列式。`RawPencil` 不把 $h\ne0$ 藏在标量条件里，后面的精确和移动目标公式显式附加此条件。`undo` 检查实际次数、规范化的逆关系，以及对任意旧读出的恒等式。
2. [PairDistance](../StructureCompetition/PencilSelection/PairDistance.lean) 以 65 行实欧氏系数向量对的最大范数定义 $\rho_{24}$。两个候选读出均有次数上界 24，共用同一个六门终态。程序本身没有加入 24 次的中间上界。两次各自选程序的距离不会给出这里所需的结论。
3. [OldRetraction](../StructureCompetition/PencilSelection/OldRetraction.lean) 的显式线性回缩在恢复出的旧空间上为恒等。组合规范化、乘积和回缩，响应含零读出项与 65 个线性列。[ResponseBound](../StructureCompetition/PencilSelection/ResponseBound.lean) 用 $1+65\|z\|$ 控制线性应用误差。取所有满足全域比较条件的 $c\ge1$ 的下确界并乘以 65，定义 $\Lambda$。`uniform_price` 在同一个存在量词下检验图像半代数性、对每个弱对的正性、每个旧读出的
   $$
   \operatorname{dist}(PQ+z,\overline{\mathrm{markedImage}})
   \le\Lambda(P,Q)(1+\|z\|)\rho_{24}(P,Q),
   $$
   以及任意受保护紧集上的统一上界。$\Lambda$ 的自变量只有原始系数向量对。`weak_limit` 还核对零距离时的实际闭包归属。
4. [MarkedClosure](../StructureCompetition/PencilSelection/MarkedClosure.lean) 处理直接二十次产品的扰动。[GuardedDensity](../StructureCompetition/PencilSelection/GuardedDensity.lean) 再用非退化真实乘积的稠密性，给出普通图、双标记图、受保护图三者的闭包相等。`genuine_chart` 同时核对双标记图上的每一点都来自恰 44 次的实际七门输出，保留任意旧读出。闭包等式不要求三个原像相同。
5. `moving_target` 对每个实多项式的系数向量直接展开式 (10)，特别覆盖 $\Pi_{44}$ 的所有向量，包括顶项为零的目标。`single_mark` 保留 $h\ne0$ 且至少一个真实位置，仍得同一下确界。反向不等式使用稠密真实对上罚项恰为零。这里移动目标距离是到双标记图闭包的距离。
6. `fixed_target` 将候选谓词 $R$ 放在外层。只要 $R$ 包含全部受保护的双标记对，球面上令 $D_R$ 为所有精确输出的罚项与单点 1 的并集的下确界，则
   $$
   E_7\le\operatorname{ess\,sup}D_R,\qquad
   E_7=0\iff\operatorname{ess\,sup}D_R=0 .
   $$
   `both_versions` 核对式 (9) 的两个原始选择。`fullError` 从所有实际恰 44 次七门输出的闭包取距离，在 45 维目标空间的单位球上取上确界。右侧采用该空间 Lebesgue 测度的角测度。精确读出条件下 $\|z\|=\|Y-PQ\|$，与原式一致。
7. [SevenFlag](../StructureCompetition/PencilSelection/SevenFlag.lean) 对 45 个系数代数独立的实际七门目标给出清理后的强制历史。`unique_flag` 在包外直接写出逆时序的七个三元组。[GateCheck](../StructureCompetition/PencilSelection/GateCheck.lean) 用 `decide +kernel` 计算筛选，结果接受内核重放。该结论涉及整理后的历史，不要求原始冗余写法唯一。
8. [SevenExceptions](../StructureCompetition/PencilSelection/SevenExceptions.lean) 对全实际像减受保护实际像的差集取闭包，得到包含它的多项式零集，其补集为满测度。结合锥性得到球面零测。`sphere_exceptions` 在同一满测集合上检查实际像归属等价和闭包归属等价。`zero_sphere` 进一步在 $E_7=0$ 下给出几乎处处的精确受保护双标记弱解。这不蕴含每个球面点有精确表示。

## 复现结果

Lean 4.37.1 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。空目录核对九个依赖的提交和已跟踪状态，扫描源码禁用构造，按导入顺序单线程执行 `lean --trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -Dformat.width=1000000`。闭包 303 个模块全部冷编，原批次 199 个加此前独立重放的实投影 17 个，逐一比对源码、648 件对象的字节、逐常量记录和完整重放行。其余 87 个模块逐项执行 `leanchecker -v`，包括 [RealProjection.AtZero](../StructureCompetition/RealProjection/AtZero.lean)。909 件对象重放前后摘要不变。

对 `import all` 后遍历的常量核对 `collectAxioms` 与 `#print axioms`，再从入口按公开名字打印。闭包共 4855 条常量、3390 条定理常量、1989 条源码具名证明，其中 1973 条公开。236 个本包模块含 3627 条常量和 1424 条具名证明。新增 86 个本包模块含 1005 条常量、735 条定理常量、495 条公开具名证明。新增本包常量中 944 条依赖三项标准公理，28 条无公理，19 条仅用 `propext`，14 条用 `propext` 和 `Quot.sound`。上游也只使用许可子集。另有以下十一条外部证明通过严格编译、公理打印及重放。

|对象|SHA-256|
|---|---|
|236 源原始冻结清单|`beea6c7b7dc9c191e91d00b4a69574450c22bb0e5da4b3c8bece77fe15439948`|
|236 源按文件名排序的 `sha256sum` 行|`3cf1eedb95d3bfef9c486a813c9e3a0d35d76816403f465a5c0523dd19228cdf`|
|新增 86 本包模块名映射|`2deda12bbd5b7b62a46f49b23f7bee394558ec7a63f7a360fed021a3d2371dbb`|
|303 源和三项配置的相对路径映射|`8f6bbe6c6032c0c55aab344cd217a3d1fcb0429f8d77dad0be25feea8772f9ae`|
|909 件对象的相对路径映射|`fdb7000b5c69f70dd72030134587fa60fd6a87d1ac19ad417348eae38c26a926`|
|新增 87 条重放行|`aa7ed447536277a0dc006646bdb7b124332c8ee11159669fb51909fd4b302c53`|
|全部 303 条重放行|`347c69ce06713b290039fa5cbbec9676223f85aedd1f506c3f28d821aa00c647`|
|全部常量检查器|`15e4c0780cbc28b54070dd0fdd2115b5cabc586163f769cc9c32dc8e8a2ca2e1`|
|全部常量检查结果|`ced3743345ba5bbde932a9da27d6880dffb9e4332a882826f38e1502c621c0f6`|
|公开具名证明打印文件|`9459f3d655532a4814fcad89a7983468d143be2698944de8c6f4a247fd90ff2e`|
|公开具名证明打印结果|`cabfcfafba40c31e7cd6aec40985d4a5da86d457fc3146e5d44182e2917fa42a`|
|逐条记录|`f4fbab032b6ff2b8acd8663f53c5d0dde42fdd3244e86de1a24bb2845f7ccf37`|
|下附外部证明文件|`c935f20418536cf17a93269120fa6c550bd4f86ff9d54c5142ffb7381be0adec`|
|外部证明打印结果|`483d7eddbab2800aa0fc1de97e998cbf39541be252af50461409a22b39f96c21`|
|外部证明重放结果|`56a30bb6798a6a13ab08a2d5f0b4652301ad6d6839290f827a932a50566af0a3`|

映射按键排序后使用不含空格和尾换行的紧凑 JSON 计算 SHA-256。重放行按模块名排序，格式为 `replaying 完整模块名`，每行以 LF 结束。下面的外部证明另存为 `ExternalPenalty.lean` 后可单独严格编译并以 `leanchecker -v ExternalPenalty` 重放。

```lean
module

public import StructureCompetition.PencilSelection.GuardedSphere

@[expose] public section
namespace ExternalPenalty
open StructureCompetition StructureCompetition.PencilSelection StructureCompetition.RealProjection
open Polynomial Filter Topology MeasureTheory
open scoped Polynomial
noncomputable section

theorem undo (Q : RawPencil) :
    Q.f.natDegree = 24 ∧ Q.g.natDegree = 20 ∧
    trialFirst Q.f = Q.F ∧ trialSecond Q.f Q.g = Q.G ∧
    ∀ z ∈ Q.old, trialProduct Q.f Q.g + trialRetraction Q.f Q.g z = Q.f*Q.g+z :=
  ⟨Q.degree_first,Q.degree_second,Q.normalized.1,Q.normalized.2,fun _ hz => Q.trial hz⟩

theorem uniform_price :
    ∃ L : Ambient × Ambient → ℝ, SMap L ∧
      (∀ Q : RawPencil, 0 < L (coefficients Q.f,coefficients Q.g) ∧
        ∀ z ∈ Q.old, Metric.infDist (coefficients (Q.f*Q.g+z)) (closure markedImage) ≤
          L (coefficients Q.f,coefficients Q.g)*(1+‖coefficients z‖)*rho24 Q.f Q.g) ∧
      (∀ S : Set TrialSpace, IsCompact S → (∀ x ∈ S, GuardedTrial x) →
        ∃ M : ℝ, ∀ x ∈ S, 0 < L x ∧ L x ≤ M) :=
  ⟨comparisonFactor,marked_comparison⟩

theorem weak_limit (Q : RawPencil) (h : rho24 Q.f Q.g = 0) :
    ∀ z ∈ Q.old, coefficients (Q.f*Q.g+z) ∈ closure markedImage := by
  intro z hz
  rw [← ordinary_marked_equal]
  exact Q.zero_transfer hz h

theorem genuine_chart : closure ordinaryImage = closure guardedImage ∧
    (∀ x ∈ markedImage, ∃ p : ℝ[X], p.natDegree = 44 ∧
      (∃ V, Program initial 7 V ∧ p ∈ V) ∧ coefficients p = x) :=
  ⟨ordinary_marked_equal.trans marked_guarded_equal,fun _ hx => marked_actual hx⟩

theorem moving_target (Y : ℝ[X]) :
    Metric.infDist (coefficients Y) (closure markedImage) =
      sInf {c | ∃ Q : RawPencil, Q.P.h ≠ 0 ∧ ∃ z ∈ Q.old,
        dist (coefficients Y) (coefficients (Q.f*Q.g+z)) +
          comparisonFactor (coefficients Q.f,coefficients Q.g)*
          (1+‖coefficients z‖)*rho24 Q.f Q.g = c} :=
  penalty_identity _

theorem single_mark (Y : Target44) :
    markedCost Y.val = sInf {c | ∃ Q : RawPencil,
      (Q.P.h ≠ 0 ∧ ∃ t, mark Q.P Q.F Q.G t) ∧
      ∃ z ∈ Q.old, dist Y.val (coefficients (Q.f*Q.g+z)) + pairPenalty Q z = c} :=
  penalty_one_mark _

def score (R : RawPencil → Prop) (v : Directions44) : ℝ :=
  sInf (insert 1 {c | ∃ Q : RawPencil, R Q ∧ ∃ z ∈ Q.old,
    coefficients (Q.f*Q.g+z) = v.val.val ∧
    comparisonFactor (coefficients Q.f,coefficients Q.g)*
      (1+‖coefficients z‖)*rho24 Q.f Q.g = c})

theorem fixed_target (R : RawPencil → Prop)
    (inclusion : ∀ Q, Q.P.h ≠ 0 → separated Q.P Q.F Q.G 0 → R Q) :
    fullError ≤ essSup (score R) angleMeasure ∧
      (fullError = 0 ↔ essSup (score R) angleMeasure = 0) :=
  full_penalty (R := R) (fun Q h => inclusion Q h.1 h.2)

theorem both_versions :
    (fullError ≤ essSup (score (fun Q => Q.P.h ≠ 0)) angleMeasure ∧
      (fullError = 0 ↔ essSup (score (fun Q => Q.P.h ≠ 0)) angleMeasure = 0)) ∧
    (fullError ≤ essSup (score hasMark) angleMeasure ∧
      (fullError = 0 ↔ essSup (score hasMark) angleMeasure = 0)) :=
  ⟨full_residual_price,full_single_price⟩

theorem unique_flag (p : ℝ[X]) (V : Reg) (g : Program initial 7 V) (v : p ∈ V)
    (e : p.natDegree = 44) (i : AlgebraicIndependent ℚ (fun j : Fin 45 => p.coeff j.val)) :
    GateHistory [(24,20,44),(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] V :=
  independent_flag g v e i

theorem sphere_exceptions :
    (∃ f : Target44 → ℝ, IsPoly f ∧ (∀ᵐ x ∂volume, f x ≠ 0) ∧
      ∀ x ∈ closure (allTargets \ guardedTargets), f x = 0) ∧
    (∀ᵐ v ∂angleMeasure, (asVector v ∈ allSevenImage ↔ asVector v ∈ guardedImage) ∧
      (v.val ∈ closure allTargets ↔ v.val ∈ closure guardedTargets)) :=
  ⟨bad_polynomial,guarded_sphere⟩

theorem zero_sphere (h : fullError = 0) :
    ∀ᵐ v ∂angleMeasure, ∃ Q : RawPencil, Q.P.h ≠ 0 ∧ separated Q.P Q.F Q.G 0 ∧
      ∃ z ∈ Q.old, coefficients (Q.f*Q.g+z) = v.val.val := by
  filter_upwards [full_guarded_ae h] with v hv
  obtain ⟨Q,⟨hr,hs⟩,z,hz,he⟩ := hv
  exact ⟨Q,hr,hs,z,hz,he⟩

#print axioms undo
#print axioms uniform_price
#print axioms weak_limit
#print axioms genuine_chart
#print axioms moving_target
#print axioms single_mark
#print axioms fixed_target
#print axioms both_versions
#print axioms unique_flag
#print axioms sphere_exceptions
#print axioms zero_sphere

end
end ExternalPenalty
```
