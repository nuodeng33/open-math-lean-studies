# 第十章全目标弱解与方向选择的独立第四关

研究基线 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 `MultiplicationBudget/general-degree/`。先按原稿重建待核量词，再核对 [TargetPencil](../StructureCompetition/PencilSelection/TargetPencil.lean) 的冻结清单和依赖闭包。已独立复核的 236 个本包模块沿用其重放，数学核查集中在新增 62 个。审查与作者和第三关独立。

|原稿|SHA-256|
|---|---|
|`ONE-DIRECTION.md`|`f3c41dddc1d73db3e57c8e5121df20115ba7fa90914efa54d28ab7533931904c`|
|`PENCIL-SELECTION.md`|`9b1dafe2b1484eba456e63821f6aaf1253254a1eee1ca8090fed05e24496bbfc`|
|`PAIR-OBSTRUCTION.md`|`1cdde8e0684b1dc0ccdcc68c63e8328d4c4bfd2ba4b3e573cacaa5104633f12d`|
|`SEVEN-COMPETITION.md`|`5427e3988f11e692f0f03a5e707794492ea12cff67b8c8dfa51bde5c80ea4d2b`|

**结论**　对每个实首一中心化 44 次目标，已经存在同一个带真实标记的弱解，使每个给定方向分别有六门实现，整空间可用七门实现。分离下界可以后选。对任意未规范化的恰 44 次实目标，也存在满足高位条件且至少有一个标记的精确弱解。移动目标误差的正值线性比较通过。这里的整空间七门实现不等同于目标 $FG+w$ 的七门求值。对于该空间六门共同逼近的排除、一般目标的五门下界、两条带三次修正的异号位置以及复数域内第二真实位置的排除，均不在此冻结点提前验收。

## 弱解存在性的量词

1. [SeedPrefix](../StructureCompetition/PencilSelection/SeedPrefix.lean) 固定四次参数 $d=-1/2$，$0$ 号坐标为 $e$，$1$ 至 $6$ 号为 $H$ 的 6 至 1 次行，$7$ 和 $11$ 开始的两组为两个十二次输入的低修正。$15$ 号为 $c$，$16$ 和 $23$ 开始的七项按降幂排列。$30$ 号为 $b$，$31$ 和 $37$ 开始的六项为旧读出。[SeedFamily](../StructureCompetition/PencilSelection/SeedFamily.lean) 的输出即 $FG+E$，43 个目标行按 0 至 42 递增。由 `WeakRecipe.centered` 和系数外延性恢复完整多项式，包括中心行和首项。
2. [JetCertificate](../StructureCompetition/PencilSelection/JetCertificate.lean) 使用整数二进有理包围，基本单位为 $2^{224}$。表值和 43 行检验在 [JetNumbers](../StructureCompetition/PencilSelection/JetNumbers.lean) 经过 `decide +kernel`。`certificate` 在包外直接检查最大范数、同一个线性算子 $B$ 和半径 $2^{-100}$ 的闭盒，得到
   $$
    \|Bz\|\le2^{32}\|z\|,\qquad\|B\Psi(z_*)\|\le2^{-160},\qquad
    \|B\Psi(x)-B\Psi(y)-(x-y)\|\le\|x-y\|/4 .
   $$
   这是原文第 1 节另列的前向包围路线。这里用两点差控制压缩，中心项验到 $2^{-160}$。原稿第一套区间计算的 $2^{-180}$ 未用作前提。
3. [SeedRegular](../StructureCompetition/PencilSelection/SeedRegular.lean) 与 [SeedInverse](../StructureCompetition/PencilSelection/SeedInverse.lean) 从压缩估计得到解，使用有限维可逆性从乘以 $B$ 后的等式恢复原 43 行。`regular` 对每个 $\|y\|_\infty\le2^{-135}$ 检查进入开盒、精确命中、Jacobian 可逆、所选逆在该点解析和大闭盒中的唯一性。目标小闭盒的边界包括在内。
4. [RestoredData](../StructureCompetition/PencilSelection/RestoredData.lean) 用 $s=\sqrt{-2d}>0$ 恢复任意足够负的 $d$。分别以 24、20、44 为指定次数恢复两因子和旧项。`uniform_choice` 先给出任意实数界 $M$，在同一负向尾段对所有满足低行界的目标同时成立。$\mathrm{res}(H/L)$ 对应的 $h$ 严格为负。给定目标后，所选因子和旧项的每个系数都在该尾段逐点实解析。`full_target` 用可逆平移和非零首项归一化，直接核对未中心化、未首一的实际多项式等式。

## 方向与误差

- [RootChecks](../StructureCompetition/PencilSelection/RootChecks.lean) 的两个实根分别在 $(0.23,0.25)$ 和 $(0.36,0.38)$，检验包含全部指定参数盒。根处的斜率系数、截距和行列式等满足切换条件。结合无穷端检验，经 [ScaledRealization](../StructureCompetition/PencilSelection/ScaledRealization.lean) 还原。这里的正实位置用于方向选择，与 `ONE-DIRECTION` 第 2 节所述带三次修正的两位置必须区分。
- `every_direction` 把同一 $P,F,G,w$ 放在全部方向和全部间距 $R$ 之前。任取 $(a,b)\ne(0,0)$ 后，可在指定三维修正空间中取 $f,g$，使 $af+bg=0$，同时保留两因子从七次起的全部系数，并用同一个六门程序得到这次修正后的两方向。`uniform_choice` 还检查同一弱解上对所有间距都有两规则和有限解析弧。`common_choice` 分别证明每个旧空间扩张内读出有六门实现、全空间可从原四门空间再加三门共同实现。
- [ConeEstimate](../StructureCompetition/PencilSelection/ConeEstimate.lean) 在固定维数和固定测试次数下先选正比较常数，再量化集合、误差和例外多项式。[ChartEstimate](../StructureCompetition/PencilSelection/ChartEstimate.lean) 将一般估计应用于全七门像与受保护像。`chart_linear_all` 对所有包含真实受保护双标记的候选谓词 $R$ 使用同一 $C$。移动目标罚项的最大值实际取得，且位于 $E_7$ 与 $C E_7$ 之间。此结论不把上一批式 (9) 的固定目标罚项在正误差时也替换为同样的上界。

## 复现结果

Lean 4.37.1 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。空目录检查九个依赖的提交和已跟踪状态、扫描禁用构造，单线程按导入顺序以 `lean --trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -Dformat.width=1000000` 冷编译全部 365 模块。先前的 303 模块逐一比较源码、909 个对象字节、常量记录和独立重放行，全部相同。新增 62 模块逐一 `leanchecker -v` 重放。1095 个对象前后摘要相符。

以 `import all` 检查全部常量的 `collectAxioms` 和 `#print axioms`，再从入口按公开名字打印。闭包总计 5949 条常量、4028 条定理常量、2303 条源码具名证明，其中 2287 条公开。本包 298 个模块含 4721 条常量、1738 条公开具名证明。新增 1094 条常量、638 条定理常量和 314 条公开具名证明。新增常量中 769 条依赖三项标准公理，240 条不依赖公理，71 条仅用 `propext`，12 条用 `propext` 与 `Classical.choice`，2 条用 `propext` 与 `Quot.sound`。上游仅依赖许可子集。七条外部证明另行严格编译、打印和重放。

|对象|SHA-256|
|---|---|
|298 源原始冻结清单|`63c3bfd2d2cf5c36a997d48c439be76407200b759726679ce4fd18c660e4aa22`|
|298 源按文件名排序的 `sha256sum` 行|`af78512a5384be1ba0cc20e81b100aefca66857245d2383d38b3e91da7350099`|
|新增 62 模块名映射|`38374886e10929042c4156d34b592cde991358e81f49ea326f12ea95d0cd6e1d`|
|365 源和三项配置的相对路径映射|`4e4f10a4180a68aad9fcc90569707dbfe25bddfa0fc96308d805263e8a18bb7c`|
|1095 个对象的相对路径映射|`b3aa0e485ed8585dbdfd2c0f3eb11f4ecfaec97f9bc3e5414444f14eb09af184`|
|新增 62 条重放行|`152337475bb275c50ee0fa4575e576d5f116cb475dac793dff791805d7053e94`|
|全部 365 条重放行|`fb2d6a5f4b22a6c49d16c64db01dcecca735e96c39b8749d256c16c4b3700633`|
|全部常量检查器|`3504d468174c374ccbcff80c066ca48773355bc605fb7ae698b4539aa6124601`|
|全部常量检查结果|`000dfde3a717663fd83a46e7b1dbf5b88be5c59639b7a49e9234ae6fae0e9c20`|
|公开具名证明打印文件|`26835d0669d4367f1ac6968e53cd345c27002ded178d0101b5c047cbd030941a`|
|公开具名证明打印结果|`c2cb364879a3d116ce58b421ec5f9882bb68967ea887582e3f0c9deaf7098280`|
|逐条记录|`0c14b940de2df19c5a6f1797dd2cdbf9abaddffbd50b7ffddf99523020e0ef66`|
|下附外部证明文件|`95066a093542bea5f1d97c2e7338afa7d6a01691aea7a842600783b87a942736`|
|外部证明打印结果|`47acb603e7b475f932b58731206aebeb8153fe59cdd224086e7722eaecf33d98`|
|外部证明重放结果|`e3dd957cffed67134175373cc4e733781c0977ea83e666862ab7fe2c394da69c`|

映射按键排序后使用不含空格和尾换行的紧凑 JSON 计算 SHA-256。重放行按模块名排序，格式为 `replaying 完整模块名`，每行以 LF 结束。下面的外部证明另存为 `ExternalTail.lean` 后可单独严格编译并以 `leanchecker -v ExternalTail` 重放。

```lean
module

public import StructureCompetition.PencilSelection.TargetPencil

@[expose] public section
namespace ExternalTail
open StructureCompetition StructureCompetition.PencilSelection
open Polynomial Filter Topology MeasureTheory
open scoped Polynomial ContDiff
noncomputable section

theorem chart_linear_all :
    ∃ C > (0:ℝ), ∀ R : RawPencil → Prop, (∀ Q, GuardedMarks Q → R Q) →
      fullError ≤ movingError R ∧ movingError R ≤ C * fullError ∧
      IsGreatest (Set.range (fun v : Directions44 =>
        sInf (restrictedCosts R v.val.val))) (movingError R) := by
  obtain ⟨C,hC,h⟩ := pair_penalty.2.2.2
  exact ⟨C,hC,fun R hr => ⟨(h R hr).2.2.2.1,(h R hr).2.2.2.2,moving_greatest hr⟩⟩

theorem certificate :
    ∃ B : (Fin 43 → ℝ) →ₗ[ℝ] (Fin 43 → ℝ),
      (∀ z, ‖B z‖ ≤ 2^32*‖z‖) ∧ ‖B (seedMap seedCenter)‖ ≤ 1/2^160 ∧
      ∀ x ∈ Metric.closedBall seedCenter (1/2^100),
        ∀ y ∈ Metric.closedBall seedCenter (1/2^100),
        ‖B (seedMap x) - B (seedMap y) - (x-y)‖ ≤ (1/4)*‖x-y‖ :=
  ⟨seedInverse,certified_system.bound,certified_system.small,certified_system.error⟩

theorem regular (y : Fin 43 → ℝ) (hy : ‖y‖ ≤ 1/2^135) :
    seedSolve y ∈ Metric.ball seedCenter (1/2^100) ∧
    seedMap (seedSolve y) = y ∧
    (fderiv ℝ seedMap (seedSolve y)).IsInvertible ∧
    ContDiffAt ℝ ω seedSolve y ∧
    ∀ z ∈ Metric.closedBall seedCenter (1/2^100),
      seedMap z = y → z = seedSolve y := by
  obtain ⟨hm,he,hr,ha⟩ := monomial_inverse hy
  exact ⟨hm,he,hr,ha,fun _ hz hz' => certified_system.one_to_one hz
    (Metric.ball_subset_closedBall hm) (hz'.trans he.symm)⟩

theorem uniform_choice (M : ℝ) :
    ∀ᶠ d : ℝ in atBot, ∀ Y : ℝ[X], Y.Monic → Y.natDegree = 44 → Y.coeff 43 = 0 →
      ‖(fun i : Fin 43 => Y.coeff i.val)‖ ≤ M →
      let P := chosenPrefix Y d
      let F := chosenFirst Y d
      let G := chosenSecond Y d
      let w := chosenOld Y d
      P.d = d ∧ P.h < 0 ∧ Program initial 4 P.V ∧
      F.Monic ∧ F.natDegree = 24 ∧ G.Monic ∧ G.natDegree = 20 ∧
      F ∈ P.V*P.V ∧ G ∈ P.V*P.V ∧ w ∈ P.V ∧ Y = F*G+w ∧
      (∃ s, mark P F G s) ∧ PairGuards F G ∧
      (∀ R, TwoRules P F G R ∧ FiniteArcs P F G R) ∧
      AnalyticRowsAt (chosenFirst Y) d ∧ AnalyticRowsAt (chosenSecond Y) d ∧
      AnalyticRowsAt (chosenOld Y) d := by
  filter_upwards [bounded_tail M] with d hd
  intro Y hm ht hc hb
  have h := hd Y ⟨hm,ht,hc⟩ hb
  have f := h.recipe.standard
  exact ⟨h.quartic,h.residue,program_V _,f.first,f.deg1,f.second,f.deg2,
    h.recipe.square.1,h.recipe.square.2,h.old,h.value,h.recipe.marked,h.guards,
    fun R => ⟨h.two_rules R,(h.two_rules R).arcs⟩,h.analytic.2.2.2.2⟩

theorem full_target (Y : ℝ[X]) (ht : Y.natDegree = 44) :
    ∃ Q : RawPencil, Q.P.h ≠ 0 ∧ (∃ s, mark Q.P Q.F Q.G s) ∧
      ∃ z ∈ Q.old, Q.f*Q.g+z = Y := by
  obtain ⟨Q,⟨hr,hs⟩,hz⟩ := exact_weak_target ht
  exact ⟨Q,hr,hs,hz⟩

theorem every_direction (Y : ℝ[X]) (h : centered44 Y) :
    ∃ P : Prefix, ∃ F G : ℝ[X], ∃ w ∈ P.V, Y = F*G+w ∧
      WeakRecipe P F G ∧ ∀ a b : ℝ, a ≠ 0 ∨ b ≠ 0 → ∀ R : ℝ,
      ∃ f ∈ P.D, ∃ g ∈ P.D, C a*f+C b*g = 0 ∧
      (∀ n : ℕ, 7 ≤ n → (F+f).coeff n = F.coeff n ∧ (G+g).coeff n = G.coeff n) ∧
      separated P (F+f) (G+g) R ∧ Program initial 6 (P.plane (F+f) (G+g)) ∧
      C a*F+C b*G ∈ P.plane (F+f) (G+g) := by
  obtain ⟨P,F,G,w,_,hR,_,_,_,hw,he,_,each⟩ := one_pair_every_direction h
  exact ⟨P,F,G,w,hw,he,hR,each⟩

theorem common_choice (Y : ℝ[X]) (h : centered44 Y) :
    ∃ P : Prefix, ∃ F G : ℝ[X], ∃ w ∈ P.V, Y = F*G+w ∧ PairGuards F G ∧
      (∀ p ∈ P.plane F G, ∀ R, ∃ f g, separated P f g R ∧
        Program initial 6 (P.plane f g) ∧ P.V ≤ P.plane f g ∧ p ∈ P.plane f g) ∧
      ∃ S, Program P.V 3 S ∧ Program initial 7 S ∧ P.plane F G ≤ S := by
  obtain ⟨P,F,G,w,hc,_,_,_,_,_,_,hi,hs⟩ := chosen_pencil h
  exact ⟨P,F,G,w,hc.old,hc.value,hc.guards,hi,hs⟩

#print axioms chart_linear_all
#print axioms certificate
#print axioms regular
#print axioms uniform_choice
#print axioms full_target
#print axioms every_direction
#print axioms common_choice

end
end ExternalTail
```
