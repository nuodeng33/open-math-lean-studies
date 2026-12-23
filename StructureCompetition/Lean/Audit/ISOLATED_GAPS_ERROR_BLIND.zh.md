# 第十章孤立缺口、任意两步和联合误差的独立第四关

基线为研究提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 `StructureCompetition/ISOLATED-GAPS.md`，SHA-256 `c8c0089a363f5a3e865a6c8845f8c676b927ab0135b81b1cded02f18ab4b5162`。对第 1 至 4、6 节，先按原文确定检验对象，再对 [Definable](../StructureCompetition/IsolatedGaps/Definable.lean) 的闭包做增量独审。前一批为 27 个本包模块，本次增至 60 个。复核独立于作者和第三关。

**结论**　新增证明覆盖仿射恢复、任意两次实际乘法扩张的薄性、降次超平面、扩大像的半代数闭锥和三组联合误差的严格分离。原规则允许的非指定中间次数扩张被包含在扩大像中。下附 `sandwich` 在包外验证稠密判据和正半径缺口对所有中间集合均成立。本批 `jointError` 的定义使用扩大像，其具体正值不应直接赋给原规则。比较模型保留自由二次折叠算子，不给出 MF-25 的反例。

## 数学核查

1. [Prepared](../StructureCompetition/IsolatedGaps/Prepared.lean) 的 `Basic.prepared` 从每个原始基本状态提取约化数据，保留符号选择及第三降项为零的分支。`Prepared` 允许任意满足支撑约束的其余数据，并未要求它们满足位置参数 $c$ 对应的折叠方程。`normalized_states` 检查包含关系和基本状态维数恰为 $m+2$。两步放宽只用于第八层的新增部分。
2. [Overshoot](../StructureCompetition/IsolatedGaps/Overshoot.lean) 排除首次直达与先到 64 再消去得 56 的可能。[Table](../StructureCompetition/IsolatedGaps/Table.lean) 按真实首门后去旧行的新枢轴 $j$ 分类，其可能值为 $52,44,36,28,24$。$28$ 与 $24$ 均包含 $20+12$ 消去旧 32 行的分支。降至 24 时，[DropTwentyFour](../StructureCompetition/IsolatedGaps/DropTwentyFour.lean) 用 28 行确定十二次操作数的八次自由坐标，故这一分支首门只付 8。两门操作数总计最多 21。有限分支筛查以 `decide +kernel` 等内核可重放的证明完成。
3. [BasisField](../StructureCompetition/IsolatedGaps/BasisField.lean) 在规范化六门状态先付 23，再加两门至多 21，最后读出包括首项系数至多 10，总计 54。这里尚未恢复输入仿射作用。`unrestricted` 对任何两次门、任何恰 56 次读出给出此系数域上界，再任取 $a,b$ 检验代入 $aX+b$ 后 57 个系数不可能在 $\mathbb Q$ 上代数独立。没有额外的中间次数限制。两项仿射参数使上界为 56，允许自由输出首项，和原稿固定首项后的 55 对 56 相符。
4. [Quantify](../StructureCompetition/IsolatedGaps/Quantify.lean) 将可变空间及任意指定门数的选择写成有限维投影。[Exception](../StructureCompetition/IsolatedGaps/Exception.lean) 用有理多项式的可数性及单个非零多项式的零集零测证明独立向量稠密。半代数性将无内点提升为闭包包含于一个非平凡多项式的零集。此步避免从逐点代数相关直接推断闭包仍薄。`actual_included` 检查真正的六门基本状态经任意两步、恰 56 次读出和可逆仿射换元均在 `added .eight` 内，`thin` 核对其闭包内部为空。
5. [Dilation](../StructureCompetition/IsolatedGaps/Dilation.lean) 对全部实数使用连续实立方根。`all_slices` 将恢复后的规定次数扩张读出 `Full` 精确拆成零第三降项和归一化第三降项为一两片，均带可逆仿射换元和非零输出缩放。[AllGates](../StructureCompetition/IsolatedGaps/AllGates.lean) 令 `baseSet` 为此像，`total` 再加任意两次扩张。[OpenChart](../StructureCompetition/IsolatedGaps/OpenChart.lean) 在顶项和中心化第三降项非零处连续下降到规范数据，保留原折叠缺口中的开集，再避开新增像闭包。`semialgebraic` 核对基本像、扩大像和扩大像在实欧氏坐标下的闭包。
6. [Negative](../StructureCompetition/IsolatedGaps/Negative.lean) 使用严格齐次不等式
   $$
    2nY_nY_{n-2}<(n-1)Y_{n-1}^2 .
   $$
   该条件在恰降一次时仍满足，并在附近恰 $n$ 次向量上给出中心化第二降项为负。`drop` 验证这些附近点在基本像内，且整个最高行消失的超平面在基本像闭包内。
7. `sandwich` 对任意 $\mathrm{baseSet}\subseteq A\subseteq\mathrm{total}$ 直接证明
   $$
   \overline A=\mathbb R^{n+1}\iff |m-c|\ge1/2.
   $$
   右边成立时所有恰 $n$ 次向量已经在 $A$，包括等号端点。反向严格区间内存在避开 $\overline A$ 的正半径球。该结论无需给 $A$ 增添半代数或闭性假设。
8. [Worst](../StructureCompetition/IsolatedGaps/Worst.lean) 按完整实欧氏系数范数测量到扩大像闭锥的距离。`worst` 对三个层次及任意实位置给出严格正值窗口、零值窗口、误差小于一和单位向量取到最坏值。`false_transfers` 在每一实 $C$、每一 $\alpha>0$ 下检查原稿第 6 节的三项反向严格不等式。三项各用自己的位置参数 $6,7,8$，因而对应三个比较模型。

本冻结点没有以 `Prepared` 推出反向的 `Basic`，也未从任意两步的薄性推出 $44\to56$ 一步的满维性。第 3 节式 (8) 的余式小行列式、第 5 节的加强和原规则单独的误差定义留待扩展批次。

## 复现结果

从空目录开始，核对 Lean 4.37.1 `6be762c4573d467cf3159beda61a8e74cc269a36`、mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` 和九个依赖各自提交及已跟踪状态。扫描禁用构造，单线程按导入次序执行 `lean --trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -Dformat.width=1000000`。全部 350 个模块冷编。317 个模块对照历次独立重放，逐一核对源码、951 份对象字节、常量记录和重放行。新增 33 个模块逐项执行 `leanchecker -v`。1050 份对象重放前后摘要一致。

`import all` 后逐项比对 `collectAxioms` 与 `#print axioms`，另从入口按公开名字打印。闭包 5520 条常量、3976 条定理常量、2323 条源码具名证明，其中 2307 条公开。60 个本包模块 952 条常量和 392 条公开具名证明。新增 396 条常量、340 条定理常量及 190 条公开具名证明。新增 363 条仅用三项标准公理，17 条不用公理，8 条仅用 `propext`，8 条用 `propext` 和 `Quot.sound`。上游也仅使用许可子集。以下十条外部证明另行严格编译、打印及重放。

|对象|SHA-256|
|---|---|
|60 源按文件名排序的 `sha256sum` 行|`d28bf0cac47695f1e9b355f988f520a8340ec723dcff62c7599c1cc60824864e`|
|新增 33 模块名映射|`d8edb7737e9eff2f97710fb68622ae3d56b916818d94080106a90944d11447e4`|
|350 源和三项配置的相对路径映射|`3076489445c69c087144ddc2982769785857f94f7a00bdc379423e80a942d691`|
|1050 件对象的相对路径映射|`065d8a0a84d12b5e5d51e071a50407d8568e4ab67e64bede83b6292e08ff273a`|
|新增 33 条重放行|`a698b19a664684ad62800a542b492cdd6e27511e61706a63e9e7e94f8b1824c4`|
|全部 350 条重放行|`3704788a8c13eb1d6a8b4372ed898552167119795e4f16f4d64bffc9e97efd3e`|
|全部常量检查器|`e9f643de659f4a77dcd7deb94d571952863f2f60009923f5cdf3803e7742f9b8`|
|全部常量检查结果|`028c3b5a37059c07d139bad7b615f93b1e4f3b7b128805af9b1244ec7a8a8b0b`|
|公开具名证明打印文件|`0ac0e6c1250b4df4fa7dc8f4b56d27017c13562dced45e2d4812acfaccee420f`|
|公开具名证明打印结果|`26d2e285762cf0a2648fa8ff8a4cc222106a5de9fa184f0c1b54bb3df6a2ad22`|
|逐条记录|`bae9d04db02adca919dd2e836b0c24b1e834dee683b4fbeb12f1a5f3f85b9a9a`|
|下附外部证明文件|`ba49fa827466d60086d5b219868299e699d373f92cae15108ba4d5b9ec651072`|
|外部证明打印结果|`01802e8159c7d4728eac6191f794f10701205d9eda047e5a0d3bb85f99060d28`|
|外部证明重放结果|`604327c6064b4e1475a23c737fd4eb6cda53bb5184bdc8d246bbb8a1684796d6`|

映射按键排序后使用不含空格和尾换行的紧凑 JSON 计算 SHA-256。重放行按模块名排序，格式为 `replaying 完整模块名`，每行以 LF 结束。下面的外部证明另存为 `ExternalIsolation.lean` 后可单独严格编译并以 `leanchecker -v ExternalIsolation` 重放。

```lean
module

public import StructureCompetition.IsolatedGaps.Definable

@[expose] public section
namespace ExternalIsolation
open StructureCompetition StructureCompetition.PencilSelection
open StructureCompetition.RealProjection StructureCompetition.IsolatedGaps
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

theorem normalized_states (l : Level) (c : ℝ) (V : Reg) (h : Basic l c V) :
    Prepared l V ∧ Module.finrank ℝ V = l.budget+2 :=
  ⟨h.prepared,h.prepared.rank⟩

theorem unrestricted (V W : Reg) (h : Prepared .six V) (p : ℝ[X])
    (t : Program V 2 W) (hp : p ∈ W) (d : p.natDegree = 56) :
    (∃ s : Finset ℝ, Known s p ∧ s.card ≤ 54) ∧
    ∀ a b : ℝ, ¬AlgebraicIndependent ℚ
      (fun j : Fin 57 => (p.comp (C a*X+C b)).coeff j.val) :=
  ⟨unrestricted_two h t hp d,two_dependent h t hp d⟩

theorem actual_included (c : ℝ) (p : ℝ[X]) (d : p.natDegree = 56)
    (V W : Reg) (h : Basic .six c V) (t : Program V 2 W) (hp : p ∈ W)
    (a b : ℝ) (ha : a ≠ 0) :
    coordinates 57 (p.comp (C a*X+C b)) ∈ added .eight :=
  ⟨p,⟨V,h.prepared,W,t,hp⟩,d,nonzero_lead d (by decide),a,b,ha,rfl⟩

theorem thin : interior (closure (added .eight)) = ∅ := added_thin .eight

theorem semialgebraic (l : Level) (c : ℝ) :
    Semi (fun x => x ∈ baseSet l c) ∧ Semi (fun x => x ∈ total l c) ∧
    Semi (fun x => readCoeffs l.degree x ∈ closure (total l c)) :=
  ⟨semi_base l c,semi_total l c,semi_closed l c⟩

theorem all_slices (l : Level) (c : ℝ) (Y : ℝ[X]) :
    Full l c Y ↔ (∃ u : Space l, Related (encode l 0 u) Y) ∨
      ∃ u ∈ exactImage l c, Related (encode l 1 u) Y := full_slices l c Y

theorem drop (l : Level) (c : ℝ) (x : VectorAt l.degree)
    (h : (make x).coeff l.degree = 0) :
    x ∈ closure (baseSet l c) ∧ ((make x).coeff (l.degree-1) ≠ 0 →
      ∀ᶠ y in 𝓝 x, (make y).coeff l.degree ≠ 0 → y ∈ baseSet l c) :=
  ⟨drop_closure h c,fun u => drop_neighborhood h u c⟩

theorem sandwich (l : Level) (c : ℝ) (A : Set (VectorAt l.degree))
    (lo : baseSet l c ⊆ A) (hi : A ⊆ total l c) :
    (Dense A ↔ 1/2 ≤ |(l.budget:ℝ)-c|) ∧
    (1/2 ≤ |(l.budget:ℝ)-c| → ∀ x, (make x).coeff l.degree ≠ 0 → x ∈ A) ∧
    (|(l.budget:ℝ)-c| < 1/2 → ∃ x, ∃ ε : ℝ, 0 < ε ∧ Metric.ball x ε ⊆ (closure A)ᶜ) := by
  refine ⟨⟨fun h => (total_dense l c).mp (h.mono hi),?_⟩,
    fun hc _ ht => lo (exact_all hc ht),?_⟩
  · intro hc x
    by_cases ht : (make x).coeff l.degree = 0
    · exact closure_mono lo (drop_closure ht c)
    exact subset_closure (lo (exact_all hc ht))
  intro hc
  obtain ⟨x,ε,he,h⟩ := (total_gap l c).mpr hc
  exact ⟨x,ε,he,fun y hy hA => h hy (closure_mono hi hA)⟩

theorem worst (l : Level) (c : ℝ) :
    (0 < jointError l c ↔ |(l.budget:ℝ)-c| < 1/2) ∧
    (jointError l c = 0 ↔ 1/2 ≤ |(l.budget:ℝ)-c|) ∧
    jointError l c < 1 ∧
    ∃ x : EuclideanAt l.degree, ‖x‖ = 1 ∧ (closedModel l c).miss x = jointError l c :=
  ⟨positive_window l c,joint_zero l c,(bounded_error l c).2,worst_attained l c⟩

theorem false_transfers (C α : ℝ) (hα : 0 < α) :
    C * jointError .seven 6 ^ α < jointError .six 6 ∧
    C * jointError .six 7 ^ α < jointError .seven 7 ∧
    C * jointError .seven 8 ^ α < jointError .eight 8 := separate_errors C α hα

#print axioms normalized_states
#print axioms unrestricted
#print axioms actual_included
#print axioms thin
#print axioms semialgebraic
#print axioms all_slices
#print axioms drop
#print axioms sandwich
#print axioms worst
#print axioms false_transfers

end
end ExternalIsolation
```
