# 第十章孤立缺口比较模型的独立第四关

原文为研究提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 `StructureCompetition/ISOLATED-GAPS.md`，SHA-256 `c8c0089a363f5a3e865a6c8845f8c676b927ab0135b81b1cded02f18ab4b5162`。先从第 1、2 节及第 3 节开头重建量词，再核对冻结清单中截至 [Bounded](../StructureCompetition/IsolatedGaps/Bounded.lean) 的 27 个模块。复核与作者、第三关相互独立。

**结论**　归一化坐标中的两族精确覆盖判据、可指定的孤立缺口、单族非稠密、去掉自由旧读出后的统一有界性，以及规定中间次数的真实追加乘法通过复核。模型的最后一步允许折叠。此结论不构成原始 MF-25 模型的反例。

## 关键量词和边界

1. [Levels](../StructureCompetition/IsolatedGaps/Levels.lean) 的三层分别有 $k=3,4,5$、预算 $m=k+3$、次数 $n=12k-4$。$B$ 依次在四门前缀 $V$ 上加入 $TH,T^2,T^3H$。`old_program` 在每层实现 $m-1$ 个真实乘法。两个平行乘积也能恢复 20、24 两个寄存器。[Prefixes](../StructureCompetition/IsolatedGaps/Prefixes.lean) 与外部 `genuine` 检查 $H^kL^{k-1}$ 的第 $n-2,n-3,n-5$ 行恰为 $(z,1,g)$。这里可实际乘出的多项式与折叠后的整个 $Y_0$ 只有指定头部相同。第三降次为零时另有 `zero_case`。
2. [Pivots](../StructureCompetition/IsolatedGaps/Pivots.lean) 从高到低剔除旧空间各行。第五降次高于全部旧枢轴，故 $g$ 保留。`Bare` 要求余项次数至多 $n-4$ 且旧枢轴处全零。[Families](../StructureCompetition/IsolatedGaps/Families.lean) 使用整个线性读出空间，维数为 $m+2$。外部 `at_most_two` 检查每一符号下裸参数唯一且标量只能为 $s$ 或 $-s$。在 $s=0$ 时两者合并。等号给出实际读出，双缺口使用严格不等式。外部 `open_test` 展开两种相反中心 $2(m-c)$、$-2(m-c)$ 及阈值 $4-z,z-2$。
3. [Window](../StructureCompetition/IsolatedGaps/Window.lean) 给出 $2<z<4$ 和 $g^2+4(m-c)^2<1$，反过来用标准头 $(3,1,0)$ 和零余项。外部 `isolate_after_extensions` 固定任意目标层 $j$，只选一次 $c=m_j$，再对任意层 $l$ 验证含追加操作的像有缺口当且仅当 $l=j$。`compensation` 对全部实数 $c$ 证明联合像在 $|m-c|\ge1/2$ 时精确全覆盖，两个单族均不稠密，包含两个临界端点。
4. [Coordinates](../StructureCompetition/IsolatedGaps/Coordinates.lean) 建立中心首一且第三降次固定时的全坐标 $\mathbb R\times\mathbb R^{n-3}$，编码与解码互逆。[OpenMiss](../StructureCompetition/IsolatedGaps/OpenMiss.lean) 通过多项式测试证明归一化的单族和联合像均闭且半代数。`boundary` 检查在 $|m-c|<1/2$ 时补集中存在正半径开球。该开球的度量属于这些坐标。
5. [Adjoin](../StructureCompetition/IsolatedGaps/Adjoin.lean) 从任意一次真实乘法及其读出推出式 (6)。由次数先定位两个输入，允许交换和低项抵消。`one_step` 从任意基本状态出发，对任意相邻层且实际新次数正好增加 12 的首一读出，验证新状态等于旧状态加该向量，且任意目的层参数均可覆盖。[Twice](../StructureCompetition/IsolatedGaps/Twice.lean) 和 `two_steps` 仅要求中间空间含某个实际 44 次成员，无须预先首一。归一化后的一次和两次第二降次分别为 $-z^2-a$ 与 $-2z^2-z-2a$，对 $a\ge1$ 均负。零切片沿两次操作保持第三降次为零。[JointImage](../StructureCompetition/IsolatedGaps/JointImage.lean) 的 `Reach.twice` 明确保留 44 次中间条件，不能替代第 4 节的任意两乘法延伸。
6. [Meet](../StructureCompetition/IsolatedGaps/Meet.lean) 从共同高行逐级扣除，证明两个不同参数的旧空间交集精确等于 $\langle1,X,X^2,X^4\rangle$。`exact_meet` 代入 $a=1,2$。[UnitBox](../StructureCompetition/IsolatedGaps/UnitBox.lean) 在有界 $z,g$ 和去掉这四行后的单位球上用紧性取得严格正的共同下界。外部 `uniform` 在给定层选定一个 $B$ 后再任取 $c,z,g,Y$。有界的是活动坐标平方和，任意自由读出本身可无界。

本批没有交付非零第三降次的完整仿射还原与全锥闭包、全部活动直线的两端、降次一附近、一般次浸入和像维数、第 3 节后半的满维计算、第 4 节无中间次数限制的延伸等剩余结论。归一化图中的非空开缺口与整个模型的最坏误差仍需区分。

## 独立复现

在新目录按递归导入收集 125 份源码与三项配置。初始无项目对象。核对 Lean 4.37.1 `6be762c4573d467cf3159beda61a8e74cc269a36`、mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` 和九个依赖的提交及已跟踪文件状态。单线程逐模块使用 `lean --trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -Dformat.width=1000000`。禁用构造扫描通过。全部 125 模块从源码编译，首次在核对上轮重放行时发现独立检查脚本误将换行当成两个字符。修正脚本后，原构建和复核的 375 份对象摘要、逐项公理报告和公开证明打印摘要完全一致。

上游 98 模块中有 80 个已由前次铅笔选择独立重放，18 个已由半代数几何独立重放。逐模块比较源码、三类对象字节、每条常量记录与逐模块重放日志，全部相同。另对 27 个本包模块逐个执行 `leanchecker -v`。对 125 模块的 2323 条常量以 `import all` 对照 `collectAxioms` 与 `#print axioms`，含 1725 条定理常量和 991 条按源码位置核验的具名证明。再仅导入 `Bounded` 对全部 975 条公开具名证明逐条打印。本包 556 条常量，含 427 条定理常量和 202 条公开具名证明。427 条用三项公理，102 条不用公理，15 条仅用 `propext`，8 条用 `propext` 和 `Quot.sound`，4 条用 `propext` 和 `Classical.choice`。上游全部仅用许可子集。下附 11 条外部证明均通过同样严格的编译、打印与重放。

|对象|SHA-256|
|---|---|
|27 源按文件名排序的 `sha256sum` 行|`b868441fd8d2e8c6e36d3b7838d6142697632a3abdc9a045ca3a22023b21a53b`|
|27 个模块名映射|`1078c206de09bfb8a04d690ebb3d60efefce1b95850458eebfc705fed7040666`|
|125 源与三项配置的相对路径映射|`8f894be12ac217f53f491b0511e264f556baac1038ba055fb84a914a70e709f9`|
|375 个对象的相对路径映射|`366e780920f0b8a459474f7746878e330f374c5c3ae333bc36174b951e81c38c`|
|27 条本包重放行|`a78eda33db14999a8b84000b62aedc84763e419598e7f5b23f9d96d97be2b33a`|
|125 条闭包重放行|`3ac69bd5490c7f2dd710f9997895f717c226e0f9e0f58ccb538224c8404d94b1`|
|全部常量检查器|`22ffaededc2a258c28d813d306e42b79f44cb1c8fc1f98360d4e94a6a639c498`|
|全部常量检查结果|`05da1556d45f46b819eb93f054c71038becbc34ace4057bba4477a84ae3d2884`|
|公开具名证明打印文件|`ca400e8d42a5c87240a5ea18d6c672c54ce5f32b8395582effc57d1b9fff3cdc`|
|公开具名证明打印结果|`1dcbf2ebdf2b5948f36772f1c68e7fdb1ccfb7415e6bc689c6cf32412a738fee`|
|逐条记录|`75f0d18231a2cfb3b2cf5147bb865a0f51a22d1f09b702aa5ad93791a1dfe17c`|
|下附外部证明文件|`a253a7f040025e5d2710ad8c70fb8ea092429d964b3ecd73f6b2e708a4471b22`|
|外部证明打印结果|`76c82166224aac2a21d302288c4f70a608a76c39b0d15b0f33817218fa7f4b42`|
|外部证明重放结果|`6d825db5bcf62fcce7df3bc9691a703f53c6ebdeaa8654cb5729cf1e488eea51`|

映射按键排序后使用不含空格和尾换行的紧凑 JSON 计算 SHA-256。重放行按模块名排序，格式为 `replaying 完整模块名`，每行以 LF 结束。下面的外部证明另存为 `ExternalIsolated.lean` 后可单独严格编译并以 `leanchecker -v ExternalIsolated` 重放。

```lean
module

public import StructureCompetition.IsolatedGaps.Bounded

@[expose] public section
namespace ExternalIsolated
open StructureCompetition StructureCompetition.PencilSelection StructureCompetition.IsolatedGaps
open Polynomial Submodule Module
open scoped Polynomial
noncomputable section

variable {l m : IsolatedGaps.Level} {c z g : ℝ} {Y Z M : ℝ[X]} {W S R : Reg}

theorem genuine (l : IsolatedGaps.Level) (z g a : ℝ) :
    let P := normal l z g a
    let Q := P.H^l.k*P.L^(l.k-1)
    Program initial (l.budget-1) (old P l) ∧ Program initial l.budget (augment (old P l) Q) ∧
      Q.coeff (l.degree-2) = z ∧ Q.coeff (l.degree-3) = 1 ∧ Q.coeff (l.degree-5) = g := by
  dsimp only
  rw [← product_eq]
  exact ⟨old_program _ _,unrestricted_program _ _,(normal_head l z g a).2⟩

theorem zero_case (h : Head l Y z 0 g) (c : ℝ) :
    InImage l c Y ∧ Head l (realProduct (zeroSlice l z g) l) z 0 g :=
  ⟨(extended_iff h.degree h.top c).mpr (Or.inl ⟨z,g,h⟩),zero_head l z g⟩

theorem at_most_two {σ : Side} {b d : ℝ[X]} {s t : ℝ}
    (h : Head l Y z 1 g) (hb : Bare l b) (hd : Bare l d) (hy : Y ∈ family l σ c b s) :
    Y ∈ family l σ c d t ↔ b=d ∧ (t=s ∨ t= -s) :=
  unique_choices h hb hd hy

theorem open_test (h : Head l Y z 1 g) (c : ℝ) :
    ¬InImage l c Y ↔
      normSq l (residual l .plus Y z g - unitRow l (2*((l.budget:ℝ)-c))) < 4-z ∧
      normSq l (residual l .minus Y z g - unitRow l (-2*((l.budget:ℝ)-c))) < z-2 := by
  rw [image_test h,miss_iff h]
  simp only [radius,Side.sign,displacement,mul_one,mul_neg_one]

theorem isolate_after_extensions (j l : IsolatedGaps.Level) :
    (∃ Y z g, Head l Y z 1 g ∧ ¬ InImage l (j.budget:ℝ) Y) ↔ l = j := by
  rw [← isolate j l]
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun h => image_test h _

theorem boundary (l : IsolatedGaps.Level) (c : ℝ) :
    (∃ x : Space l, ∃ ε : ℝ, 0 < ε ∧ Metric.ball x ε ⊆ (exactImage l c)ᶜ) ↔
      |(l.budget:ℝ)-c| < 1/2 := ball_gap l c

theorem compensation (l : IsolatedGaps.Level) (c : ℝ) :
    (∀ σ, ¬Dense (singleImage l σ c)) ∧
    (exactImage l c = Set.univ ↔ 1/2 ≤ |(l.budget:ℝ)-c|) := by
  refine ⟨fun σ => single_not_dense l σ c,?_⟩
  rw [← (closed_exact l c).closure_eq]
  exact closed_coverage l c

theorem one_step (hl : m.height = l.height+3) (hw : Basic l c W)
    (hs : Program W 1 S) (hz : Z ∈ S) (hd : Z.natDegree = m.degree)
    (ht : Z.coeff m.degree = 1) :
    S = augment W Z ∧ (∀ d : ℝ, Covered m d Z) :=
  ⟨(one_gate hl hw hs hz hd ht).2,one_gate_covered hl hw hs hz hd ht⟩

theorem two_steps (hw : Basic .six c W) (hs : Program W 1 S)
    (hm : M ∈ S) (hd : M.natDegree = 44) (hr : Program S 1 R)
    (hz : Z ∈ R) (he : Z.natDegree = 56) (hu : Z.coeff 56 = 1) :
    ∀ d : ℝ, Covered .eight d Z :=
  two_gates_covered hw hs hm hd hr hz he hu

theorem exact_meet (l : IsolatedGaps.Level) (z g : ℝ) :
    old (normal l z g 1) l ⊓ old (normal l z g 2) l = early :=
  old_intersection l z g 1 2 (by norm_num)

theorem uniform (l : IsolatedGaps.Level) :
    ∃ B : ℝ, 0 < B ∧ ∀ c z g : ℝ, ∀ Y : ℝ[X], Head l Y z 1 g → ¬ InImage l c Y →
      2 < z ∧ z < 4 ∧ g^2 + 4*((l.budget:ℝ)-c)^2 < 1 ∧
      (∑ j ∈ Finset.range (l.degree-3), ((active l Y z).coeff j)^2) < B := by
  obtain ⟨B,hB,b⟩ := bounded_miss l
  refine ⟨B,hB,?_⟩
  intro c z g Y hy hi
  have hm := (image_test hy c).mp hi
  obtain ⟨u,v,w⟩ := miss_bounds hy hm
  exact ⟨u,v,w,b Y z g c hy hm⟩

#print axioms genuine
#print axioms zero_case
#print axioms at_most_two
#print axioms open_test
#print axioms isolate_after_extensions
#print axioms boundary
#print axioms compensation
#print axioms one_step
#print axioms two_steps
#print axioms exact_meet
#print axioms uniform

end
end ExternalIsolated
```
