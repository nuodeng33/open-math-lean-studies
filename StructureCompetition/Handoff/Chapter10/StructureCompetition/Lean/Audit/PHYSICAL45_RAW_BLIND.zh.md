# 第十章 · 普通方向、体积分数与原始权重的独立盲审

第 1 至 61 个 Physical45 模块所覆盖的是 NIL-PHYSICAL-44.md 的条件性提升。两套原始根清单一旦给定，十一种内盒计数可以共用同一对紧盒。外盒至少保留三项。此结论本身没有构造原稿所需的十一组幂零目标和清单。

## 清单的量词

直接检查 [Lists](../StructureCompetition/Physical45/Lists.lean) 的 `OriginalList`。在闭形状立方体内，原始模型方程的每个正判别式解都必须已列出。完备性检查的候选解没有预先假定可逆或满足其他严格条件。因此潜在奇异解不能在检查前被删去。清单各项还须确为解、在开立方体内、满足严格约束、具有互异形状且导数可逆。内外半径满足 a<b，外计数 nᵢ≥3，立方层的第 9 号分量等于 4。

改用正间距和四个幂零形状坐标后，各有限清单共用一组 η、L。盒内延续的点根据实际形状比较，紧集上排除额外根也适用于空清单。这里的精确数目限于所述参数盒。由每个解取得真实程序与分离因子，给出可实现性和个数下界，不能据此数尽不在盒内的所有程序。

## 正体积与权重

[AllVolumes](../StructureCompetition/Physical45/AllVolumes.lean) 对每个内计数提供正的 κ、ρ，使每个正半径 r<ρ 都有普通系数球中的非空开集，体积精确等于 κ 乘球体积。此处 κ 可以依赖所选计数。m=0 时内盒的分离因子要求真空成立，七门可实现性另由外盒保证。方向球结论覆盖正负两侧的非零尺度。

[RawBound](../StructureCompetition/Physical45/RawBound.lean) 的 `Built` 从 1 与 X 开始，每次加入两次有界线性读出的乘积。到八个寄存器恰好使用六门，两个末乘因子和加入其乘积后的最终读出均受同一界约束。有限坐标上确界范数直接限制每个实系数。仅检查归一化变量的有界性不足以得出此结论。

[BoundedCounts](../StructureCompetition/Physical45/BoundedCounts.lean) 把每个盒中每个根的真实输入及有界权重、分离输入集合和精确盒计数放在一起。[AllRawWeights](../StructureCompetition/Physical45/AllRawWeights.lean) 在给定非零方向倍率后，对 11 个计数取统一权重界。体积结论也可共用一界。两类界分别量化，方向界仍可依赖倍率。外部重述从该结论消去辅助参数，使普通输出多项式上的两组有界输入和统一的原始权重界直接可见。

## 独立核验范围

本人未参与本组源码的编写。依据原稿和冻结源重建问题，未用同伴的审查报告。此记录属于第四关独立盲审，未代替作者自检或第三关。

本组共 61 个目标模块，含本地依赖共 430 个。先按 LF 规范化的源文件 SHA-256 核对当前版本。原独立验证保留了该闭包中 327 个模块的成功记录，其中本组目标 19 个。逐个核对原始源码摘要、逐常量公理记录及成功重放日志。旧记录对应原平台的构建，不把新平台的二进制视为与旧对象一致。

新增复验覆盖闭包中其余 103 个模块，其中本组目标 42 个。父依赖包含 Marks45 的 48 个模块及 Transition45 的相应子集，同一模块的独立重放只计一次。本组新增目标使用 Windows 原生作者的 61 模块版本编译的对象，单独核对源码并在重放前后比较三个 olean 部分的散列。逐模块使用 Lean 4.37.1 官方 LeanChecker.lean 的 replayFromImports 原函数，在指定模块的小批次中串行执行，核查每一项的返回和整批退出状态。没有为这些已编译的库对象另做全量冷构建。

本组重新扫描 625 个常量，含 446 个定理条目。以 collectAxioms 和 #print axioms 对照全部条目，并按行号定位 223 个命名定理，逐条另查 223 个公开定理。所有公理集合均包含于 propext、Classical.choice、Quot.sound。独立重述的 1 条命题均在 trust=0、警告视为错误、两种隐式自动参数关闭的条件下严格编译，再独立重放。

| 私有核验清单 | SHA-256 |
| --- | --- |
| 闭包源码 | a84117c86d4760934c61509acd8dc617cf2f72603dbb921de3d85e9c1a3b8595 |
| 本轮检查使用的闭包对象 | 1766f193aebd4e5b9ad2c78b64bad7908542c68413b14e52c4a6caadc13950fd |
| 逐常量记录 | f69e9d18fa733a5ff8d736f9e813b4adafc5de3f16c4292e985a1d1d62938e12 |
| 增量重放凭据 | e294eb50597c7d4bf335ba4ba1c862786ed31e354ed38944b33c735c3fa68d6b |
| 外部重述 | 514d1bcd1586f18902e8bb27d705571d53f430f787ed42d2dce6ab51a4107e4a |

## 独立重述

~~~lean
import StructureCompetition.Physical45.AllRawWeights

namespace CrossReviewPhysical
open StructureCompetition.Transition45 StructureCompetition.IsolatedGaps
open StructureCompetition.Physical45 StructureCompetition.Physical45.Weights
open StructureCompetition.Marks45 Set Metric MeasureTheory

theorem same_boxes {a b : ℝ} {w : Fin 11 → Cubic} {n : Fin 11 → ℕ}
    {inner : ∀ i : Fin 11, Fin i.val → Chart}
    {outer : ∀ i : Fin 11, Fin (n i) → Chart}
    (hi : ∀ i, OriginalList a (w i) (inner i))
    (ho : ∀ i, OriginalList b (w i) (outer i))
    (enough : ∀ i, 3 ≤ n i) (nested : a < b)
    (base : ∀ i, w i 9 = 4) (y : Center) :
    ∃ η L A : ℝ, 0 < η ∧ η < L ∧ box a η L ⊆ box b η L ∧ 0 < A ∧
      ∀ i : Fin 11, ∃ κ ρ d e : ℝ, 0 < κ ∧ 0 < ρ ∧ 0 < d ∧ 0 < e ∧
        ∀ r : ℝ, 0 < r → r < ρ →
          ∃ U : Set Coefficients, IsOpen U ∧ U.Nonempty ∧ U ⊆ ball y.center45 r ∧
            volume U = ENNReal.ofReal κ * volume (ball y.center45 r) ∧
            ∀ z ∈ U, UniformInputs (make (read45 z)) i.val d A ∧
              UniformInputs (make (read45 z)) (n i) e A := by
  obtain ⟨η,L,hη,hL,sub,δ,ε,_,_,A,hA,all⟩ := all_raw_weights hi ho enough nested base y
  refine ⟨η,L,A,hη,hL,sub,hA,fun i => ?_⟩
  obtain ⟨κ,ρ,B,d,e,hκ,hρ,_,hd,he,go⟩ := all i
  refine ⟨κ,ρ,d,e,hκ,hρ,hd,he,fun r hr tr => ?_⟩
  obtain ⟨U,op,ne,inc,size,real⟩ := go r hr tr
  refine ⟨U,op,ne,inc,size,fun z hz => ?_⟩
  obtain ⟨P,eq,res⟩ := real z hz
  rw [eq]
  exact ⟨res.first,res.second⟩

end CrossReviewPhysical
#print axioms CrossReviewPhysical.same_boxes
~~~
