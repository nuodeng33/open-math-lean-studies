# 第十章原始折叠、可变斜率及实际升阶开像的独立第四关

基线为研究提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322`。先核对 `StructureCompetition/ISOLATED-GAPS.md` 第 2 至 5 节、`check_joint_model.py` 与 `MultiplicationBudget/general-degree/PLANE-GAPS.md` 第 1 节，再复查截至 [Combined](../StructureCompetition/IsolatedGaps/Combined.lean) 的 97 源和截至 [FullPromotion](../StructureCompetition/IsolatedGaps/FullPromotion.lean) 的 118 源冻结点。60、97、118 三份清单逐项嵌套，故合并复核 58 个新增模块。审查独立于作者和第三关。

|基线材料|SHA-256|
|---|---|
|`ISOLATED-GAPS.md`|`c8c0089a363f5a3e865a6c8845f8c676b927ab0135b81b1cded02f18ab4b5162`|
|`check_joint_model.py`|`04e3a10c641fc8eb99150508f214bedaf3898e78333f2964e2b0412838af00f8`|
|`PLANE-GAPS.md`|`3e2857594bf5ffd77780ae488dec03244063bc1dd3d84ecd447b88250713e4c1`|

**结论**　原始折叠约束的任意两步扩张、加入全前缀真实乘积族和两类斜率后的联合缺口判据、低平面补集分量凸性、活动直线的两个尾端以及 $44\to56$ 的实际升阶开像均通过。上一次复核已指出的原规则与扩大像区别，在本批可直接用不同的锥和误差函数核对。这里的结论限于比较模型。未把第 5 节末段式 (9) 选出的各个真实开子族、所有一般纤维计数或真实预算间零误差传递列为本批成果。

## 原规则与两个加强

1. `true_rule` 直接从 `Basic .six c V` 和任意两个乘法门读出恰 56 次多项式，再任取可逆仿射换元，得到原规则的 `literal .eight c` 成员。[Literal](../StructureCompetition/IsolatedGaps/Literal.lean) 的定义保留相同的位置参数 $c$，没有用前批的 `Prepared` 替换。`models` 同时检验
   $$
     \mathrm{baseSet}\subseteq\mathrm{literal}\subseteq\mathrm{total},
     \qquad \mathrm{literal}\subseteq\mathrm{joint}\subseteq\mathrm{augmented}.
   $$
   `joint` 在 `literal` 上加入 `genuine` 和 `thick`。`total` 与 `augmented` 在六门基本状态处允许更宽的两步起点。原规则与联合加强各有自己的闭锥，均为半代数集。
2. `thresholds` 和 `no_power` 检查原规则及联合加强的最坏误差，二者的零值条件均为 $|m-c|\ge1/2$，等号包含在内。该范围内的恰 $n$ 次输出均在实际像内。任意不同的两层、任意实常数和任意正指数均有相应的严格反向不等式。证明只比较各模型的正值窗口，不据包含关系断言正误差数值相同。
3. [FreeHeads](../StructureCompetition/IsolatedGaps/FreeHeads.lean) 令八个前缀参数自由，后接 $H^k L^{k-1}$ 的真实乘积。[Genuine](../StructureCompetition/IsolatedGaps/Genuine.lean) 允许由任意起始层进入不低于它的指定层，追加相应数目的真实乘法，不预先指定中间次数。`unrestricted_heads` 对全部前缀、终态、读出和可逆换元检查其进入联合像，并证明所添族闭包内部为空。第 5 节式 (9) 要求再加入具有内部的受限真实图表，不能从这个薄性结果推出。
4. [Slopes](../StructureCompetition/IsolatedGaps/Slopes.lean) 用真实七门实现含 $X^4+tX^3$ 的旧空间。固定斜率的成员条件为 $4-z\le\|\mathrm{residue}_{56}\|^2$。`fixed_slopes` 检查在归一化第三降项为一时，若 $|Y_3|,|Y_4|,|Y_5|$ 的最大值超过 $3\sqrt{4-z}$，则四个固定斜率中有正负各一个正则解。
5. [Moving](../StructureCompetition/IsolatedGaps/Moving.lean) 使用 $Y_3-\alpha sY_4-\mu s^2Y_5-\nu r s^{53}=0$，其中三项符号各为正负一，$r\in\{1,2,3\}$，$s>0$ 且 $s^3>|\beta|$。交叉检查旧读出保持等式以及有符号伸缩。重根还需满足次数至多二的消去方程。[Simple](../StructureCompetition/IsolatedGaps/Simple.lean) 利用三个不同幅度得到至少一个简单根。`variable_slopes` 对任意第三降项含零，若 $|\beta|<(R/4)^3$ 且三项中至少一项分别达到 $R^{53},R^{52},R^{51}$，同时给两符号正则解及联合像归属。`slope_neighborhood` 单独保证固定缺口样点避开这部分的闭包。
6. `both_tails` 对任意首一中心化直线及任一变化的活动行，给出同一阈值 $T$，使 $|t|\ge T$ 的两个尾部对所有 $c$ 都在原规则的实际像内。`axis_full` 允许至多一个非零活动系数。`extension_lines` 在联合像闭包上核对整条直线和自由加入次数至多二的多项式。[Incidence](../StructureCompetition/IsolatedGaps/Incidence.lean) 先对全像闭包取极限方向，再固定高块。`sections` 对原规则与联合加强分别给出每个低平面补集分量的凸性。`perturb` 的坐标次序为三次、四次，原稿的 $(A,B)$ 按四次、三次列出，两者交换坐标即对应。

## 第 3 节式 (8) 和实际开像

用独立的整数系数数组重建 $H,L,T,D,Q$，以首一 $D$ 逐次消去最高项，用无分数消元求整数行列式，最后取模 1009。照原脚本的列序得到下表。六门情形先用真实十一列的前十一行，再核对添入 $X^{11}$ 后的满十二行。七门情形把 $T^2$ 从 $Q\langle E,H\rangle$ 的五列前移至这五列后，产生一次变号。

|起点|分支 $a$|原稿列序余数|Lean 的十二列顺序余数|
|---|---|---|---|
|32|1|532|532|
|32|2|20|20|
|44|1|267|742|
|44|2|654|355|

[Testing rows](../StructureCompetition/IsolatedGaps/TestRows.lean) 给出实际整数列和移位倍数。`real_duals` 对每个起点、每个符号及每一列给出实线性泛函，消去所有允许的 $qD$，并在十二列上读出单一坐标。Lean 内部用这些对偶泛函证明实独立性，不以外部余数表为公理。

[PromotedState](../StructureCompetition/IsolatedGaps/PromotedState.lean) 在六门起点强制辅助系数为零才调用真实一步乘法结论。七门起点无需此限制。`genuine_columns` 任取七门规范源参数和全部十二个变化量检查实际一步实现。`full_jacobian` 核对七门至八门的 $54$ 维规范映射在两个见证点的导数均双射。`high_vanishes` 与 `fifth_vanishes` 先固定导数核中的两条高行，随后用真实列的对偶恢复全部其余方向。六门补列映射的方阵结论不用于声称 $32\to44$ 的实际像含开集。

[SeedFold](../StructureCompetition/IsolatedGaps/SeedFold.lean) 还证明两符号的见证点对每个 $c$ 满足严格折叠条件。`actual_open` 在包外去掉参数化接口，直接将 $Q D$ 的 57 项系数向量放入来自实际七门基本状态、再接一个真乘法、恰 56 次读出和可逆换元的集合内部。开集结论同时适用于目标层存在缺口的 $c$。

## 复现结果

Lean 4.37.1 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。空目录检查九个依赖的提交和已跟踪状态，扫描禁用构造。单线程按导入次序执行 `lean --trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -Dformat.width=1000000`，全部 408 个模块冷编。350 个旧模块逐一对照源码、1050 个对象字节、常量记录和已独立执行的逐模块重放。新增 58 个模块逐项 `leanchecker -v` 重放。1224 个对象前后摘要一致。

`import all` 后逐条对照 `collectAxioms` 与 `#print axioms`，另从入口按公开名字打印。闭包 6308 条常量、4620 条定理常量、2673 条源码具名证明，其中 2657 条公开。118 个本包模块 1740 条常量和 742 条公开具名证明。新增 788 条常量、644 条定理常量、350 条公开具名证明，603 条依赖三项标准公理，91 条无公理，60 条用 `Classical.choice` 与 `propext`，33 条仅用 `propext`，1 条用 `propext` 与 `Quot.sound`。上游也只使用许可子集。十四条外部证明另行严格编译、打印和重放。

|对象|SHA-256|
|---|---|
|中间 97 源冻结清单|`cce632905db9e8ab6076059ec2f0bb50bd21939c2678bf7d5ef3c58e0d0a1a18`|
|118 源按文件名排序的 `sha256sum` 行|`65dfff1aae39ebbfc2d1ff8b5ecfabc86bc05a14a6ce1bd02d511fcb8875b0c7`|
|新增 58 模块名映射|`9a586e2bb075953fd93601a105f57287e732cfd4b4a7ed87db301a3e8d22b1fd`|
|408 源和三项配置的相对路径映射|`c16ce76b126b756a42ea1ef8301bf8c92dde85647429c11d145fb7404356460f`|
|1224 个对象的相对路径映射|`f050b38f5f34f7cdfc0e213ec51a38ebcd473c9c6feef07987e38eabcd68d33a`|
|新增 58 条重放行|`b78f2bb1726ebfd4cc36406bef65efb2cd405139d98c0896eafab0bf43ff0a71`|
|全部 408 条重放行|`734f43c73cebb26685f313a270d44d278b6339ebbd585ecec53062ebba920215`|
|全部常量检查器|`c5385ca6f99f2195ad86a83cc141e17c1a52efb65d696a6291804880dcc3f0a5`|
|全部常量检查结果|`24ff83e7f8f19029dd2467c7d5c4770822c88592ee131cf394dbe6b7c8282c9e`|
|公开具名证明打印文件|`67ceb4df5c2a9fc1ab66f1849cbbb82a015e90d1d945a9e90fab134c3543ade2`|
|公开具名证明打印结果|`f90d7c75a79f8e2f51c15a66cd614776245ab9b6202966d710e139d709e85338`|
|逐条记录|`a0287dd8f0ba0346d40c5defeddd2b4a61299fbee5b68a7690f587600e2dd174`|
|下附外部证明文件|`b4adb3539f536b0727101e6a8ef0fc137aa40cf4989c2a06b91f8ae383e42b3a`|
|外部证明打印结果|`f80bfb0462d700c2e0da04d6976543c8d5311b3da409209bbc1e4d9fe2b8d10a`|
|外部证明重放结果|`d08ca7af01de574b01ff026bb16676a422d56023f797829b4ff2aa68749c2ad8`|

映射按键排序后使用不含空格和尾换行的紧凑 JSON 计算 SHA-256。重放行按模块名排序，格式为 `replaying 完整模块名`，每行以 LF 结束。下面的外部证明另存为 `ExternalPromotion.lean` 后可单独严格编译并以 `leanchecker -v ExternalPromotion` 重放。

```lean
module

public import StructureCompetition.IsolatedGaps.FullPromotion

@[expose] public section
namespace ExternalPromotion
open StructureCompetition StructureCompetition.PencilSelection StructureCompetition.IsolatedGaps
open StructureCompetition.RealProjection Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

theorem models (l : Level) (c : ℝ) :
    (baseSet l c ⊆ literal l c ∧ literal l c ⊆ total l c) ∧
    literal l c ⊆ joint l c ∧ joint l c ⊆ augmented l c ∧
    (∀ x, x ∈ joint l c ↔ x ∈ literal l c ∨ x ∈ genuine l ∨ x ∈ thick l) ∧
    Semi (fun x => x ∈ (literalCone l c).carrier) ∧
    Semi (fun x => x ∈ (jointCone l c).carrier) :=
  ⟨IsolatedGaps.compare l c,literal_subset,joint_upper,fun _ => or_assoc,
   literal_closed_semi l c,joint_closed_semi l c⟩

theorem true_rule (c : ℝ) (Y : ℝ[X]) (hy : Y.natDegree = 56)
    (V W : Reg) (base : Basic .six c V) (steps : Program V 2 W) (out : Y ∈ W)
    (a b : ℝ) (ha : a ≠ 0) :
    coordinates 57 (Y.comp (C a*X+C b)) ∈ literal .eight c :=
  .inr ⟨Y,⟨V,base,W,steps,out⟩,hy,nonzero_lead hy (by decide),a,b,ha,rfl⟩

theorem thresholds (l : Level) (c : ℝ) :
    ((literalCone l c).error = 0 ↔ 1/2 ≤ |(l.budget:ℝ)-c|) ∧
    ((jointCone l c).error = 0 ↔ 1/2 ≤ |(l.budget:ℝ)-c|) ∧
    (1/2 ≤ |(l.budget:ℝ)-c| → ∀ x, (make x).coeff l.degree ≠ 0 →
      x ∈ literal l c ∧ x ∈ joint l c) :=
  ⟨literal_zero l c,jointCone_zero l c,fun h _ ht =>
    ⟨(IsolatedGaps.compare ..).1 (exact_all h ht),joint_exact h ht⟩⟩

theorem no_power (j l : Level) (h : l ≠ j) (C a : ℝ) (ha : 0 < a) :
    C*(literalCone l j.budget).error ^ a < (literalCone j j.budget).error ∧
    C*(jointCone l j.budget).error ^ a < (jointCone j j.budget).error :=
  original_no_transfer h C a ha

theorem unrestricted_heads (l m : Level) (le : l.budget ≤ m.budget)
    (P : Prefix) (V : Reg) (steps : Program (actual l P) (m.budget-l.budget) V)
    (p : ℝ[X]) (hp : p ∈ V) (degree : p.natDegree = m.degree)
    (a b c : ℝ) (ha : a ≠ 0) :
    coordinates (m.degree+1) (p.comp (affine a b)) ∈ joint m c ∧
      interior (closure (genuine m)) = ∅ :=
  ⟨joint_true le P V steps hp degree ha b c,(genuine_thin m).empty⟩

theorem both_tails (l : Level) (P Q : ℝ[X])
    (head : ∀ t : ℝ, MonicBlock l.height (P+C t*Q))
    (active : ∃ i, i < l.degree ∧ i ∉ baseRows ∧ Q.coeff i ≠ 0) :
    ∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, T ≤ |t| → ∀ c : ℝ,
      coordinates (l.degree+1) (P+C t*Q) ∈ literal l c := by
  obtain ⟨i,hi,off,nz⟩ := active
  obtain ⟨T,ht,h⟩ := line_ends l P Q head ⟨i,⟨hi,off⟩,nz⟩
  exact ⟨T,ht,fun _ he c => (IsolatedGaps.compare l c).1 (h _ he c).mem⟩

theorem extension_lines (l : Level) (c : ℝ) :
    (∀ x ∈ closure (joint l c), ∃ v : Plane, v ≠ 0 ∧
      ∀ t : ℝ, x + perturb l.degree (t • v) ∈ closure (joint l c)) ∧
    (∀ x ∈ closure (joint l c), ∀ p : ℝ[X], p.natDegree ≤ 2 →
      x + coordinates (l.degree+1) p ∈ closure (joint l c)) := by
  refine ⟨fun _ hx => closed_lines (fun _ h => joint_line h) hx,?_⟩
  intro x hx p hp
  apply map_mem_closure (f := fun y : VectorAt l.degree => y+coordinates (l.degree+1) p)
    (by fun_prop) hx
  intro y hy
  obtain ⟨t,ht⟩ := joint_line hy
  exact ht p (old_mem (first_of_degree hp))

theorem sections (l : Level) (c : ℝ) (x : VectorAt l.degree) (u : Plane) :
    Convex ℝ (connectedComponentIn {v : Plane | x+perturb l.degree v ∉ closure (literal l c)} u) ∧
    Convex ℝ (connectedComponentIn {v : Plane | x+perturb l.degree v ∉ closure (joint l c)} u) :=
  ⟨(plane_ruled (S := literal l c) (fun _ h => literal_line h) x).convex_component u,
    joint_convex l c x u⟩

theorem variable_slopes (Y : ℝ[X]) (z β g R c : ℝ)
    (h : Head .eight Y z β g) (hr : 0 < R) (hb : |β| < (R/4)^3)
    (large : R^53 ≤ |Y.coeff 3| ∨ R^52 ≤ |Y.coeff 4| ∨ R^51 ≤ |Y.coeff 5|) :
    RegularMove β Y 1 ∧ RegularMove β Y (-1) ∧ coordinates 57 Y ∈ joint .eight c := by
  obtain ⟨h₁,h₂,inc⟩ := large_block h hr hb large c
  exact ⟨h₁,h₂,inc.elim (fun hm => included _ _ hm) Or.inr⟩

theorem fixed_slopes (Y : ℝ[X]) (z g : ℝ) (h : Head .eight Y z 1 g)
    (large : 3*Real.sqrt (4-z) < max |Y.coeff 3| (max |Y.coeff 4| |Y.coeff 5|)) :
    ∃ a ∈ fourSlopes, ∃ b ∈ fourSlopes, a < 0 ∧ 0 < b ∧ RegularHit a Y ∧ RegularHit b Y :=
  distant_two h large

theorem real_duals (l : Level) (s : Side) (hl : l ≠ .eight) (j : Fin 12) :
    ∃ L : ℝ[X] →ₗ[ℝ] ℝ, (∀ p : ℝ[X], p.natDegree ≤ l.degree → L (p*seedD l s) = 0) ∧
      ∀ i, L (certifiedColumn l s i) = if i = j then 1 else 0 :=
  row_recovery l s hl j

theorem genuine_columns (s : Side) (u : Space .seven) (v : Twelve) :
    let W := augment (old (chosenP .seven s u) .seven) (encode .seven 1 u)
    Program W 1 (augment W (promoted .seven s (u,v))) :=
  promoted_state .seven s u v (by simp)

theorem full_jacobian (s : Side) :
    Function.Bijective (fderiv ℝ (targetMap .seven .eight s) (basePoint .seven s)) :=
  ⟨derivative_injective rfl s,derivative_onto rfl s⟩

theorem actual_open (s : Side) (c : ℝ) :
    coordinates 57 (seedQ .seven s * seedD .seven s) ∈
      interior (saturate 56 (fun p => ∃ W, Basic .seven c W ∧
        ∃ S, Program W 1 S ∧ p ∈ S)) := by
  refine interior_mono ?_ (full_promotion s c)
  rintro x ⟨p,h,hd,hp,a,b,ha,eq⟩
  exact ⟨p,step_gate h,hd,hp,a,b,ha,eq⟩

#print axioms models
#print axioms true_rule
#print axioms thresholds
#print axioms no_power
#print axioms unrestricted_heads
#print axioms both_tails
#print axioms extension_lines
#print axioms sections
#print axioms variable_slopes
#print axioms fixed_slopes
#print axioms real_duals
#print axioms genuine_columns
#print axioms full_jacobian
#print axioms actual_open

end
end ExternalPromotion
```
