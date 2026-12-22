# BinaryForms 的局部改善阶与余维一正常形独立第四关

## 范围与意见

独立核对至 `StructureCompetition.BinaryForms.CodimensionOne` 的 151 源。与[上一批 120 源](BINARY_FORMS_INCREMENT_BLIND.zh.md) 相比，新增 31 源。原报告所留的**二次改善下界与双轴三次例外的两侧精确阶**在本次入口内都已证明。另证明有且仅有一条不活跃临界线时的带参数 Chebyshev 正常形，及局部极大不能只有一条不活跃临界线。未见改变范数、缩小扰动类、提高次数门槛或只取一列趋零半径的弱化。

核对者独立于源码作者和第三关。阅读固定研究提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 原稿，再从冻结清单取源。`StructureCompetition/BINARY-CLASSIFICATION.md` 的主定理与 §5 为改善率基线，原稿 SHA-256 `e6c365db6d6e5c961226886e90a565cd88ea649f26f1b6bcb494d39c5724ff59`。`StructureCompetition/BINARY-CODIM-ONE.md` 的命题与 §1 为正常形基线，原稿 SHA-256 `93baabfcddea3370642b934552bbf665297ee38fa9f71dc1dfcebea06231177b`。这是独立模型复验，不代表人类审稿意见。

## 数学复核

1. [Rates](../StructureCompetition/BinaryForms/Rates.lean) 以 $P$ 为固定非零实型，半径取 $\|Q-P\|_B$，改善量是 $\mathcal R(P)-\mathcal R(Q)$。`Improves` 要求存在正数 $c$，每个充分小的正半径 $\delta$ 都能选到允许的非零 $Q$，改善至少 $c\delta^q$。`ImprovementLimit` 的同一半径内遍历所有允许的非零 $Q$。两种性质都证明了非零缩放下的传递。下附第一项检验把右邻域写成 $0<\delta\le r$。
2. [QuadraticRates](../StructureCompetition/BinaryForms/QuadraticRates.lean) 先做谱归一化。非平衡型由下降方向给出改善，平衡型分径向、单轴、双轴和正规网格讨论。径向已是局部极小，双轴保留三次例外，正规网格须分符号类型及最低频率项。[SharpRates](../StructureCompetition/BinaryForms/SharpRates.lean) 的 `quadratic_iff` 在 $d\ge3$ 时将二次可改善性等价于既非局部极小又不在例外轨道。这里的二次表示至少该量级，不排除某些点有更快的线性改善。
3. [DiagonalClass](../StructureCompetition/BinaryForms/DiagonalClass.lean) 将三次例外精确识别为 $1+X^3$ 对应齐次型 $x^3+y^3$ 在非零缩放、旋转、反射下的轨道。`Motion.limit` 传递全邻域上界。[CubicLimit](../StructureCompetition/BinaryForms/CubicLimit.lean) 直接用对称三次测试，若距离不超过 $\delta\le1$，能量不超过谱平方的两倍加 $102\delta^3$。对非零型及 $0\le\delta\le1/2$，比值改善不超过 $408\delta^3$。这两个数针对固定参考型。`exact_cubic` 对整个轨道给出允许依赖 $P$ 的 $c,C,r>0$，在同一个 $(0,r]$ 上同时给出存在性的下界和普遍性的上界。因此排除该轨道上的二次改善。检验没有把能量增益的系数当作比值增益的系数。
4. [InactiveForm](../StructureCompetition/BinaryForms/InactiveForm.lean) 与 [FullContacts](../StructureCompetition/BinaryForms/FullContacts.lean) 在 $d\ge3$、非恒定且谱一时，严格区分射影临界线和接触线。临界线数 $d$、接触线数 $d-1$ 等价于轨迹为
   $$
     a\cos\!\left(d\arccos\!\left(b\cos(t-s)\right)\right),\qquad
     |a|=1,\quad \cos(\pi/d)<b<1.
   $$
   从给定型出发时还可取 $s$ 为不活跃的临界角。角度计数由 [ChebSites](../StructureCompetition/BinaryForms/ChebSites.lean) 的 `chebSites` 与 [ChebChain](../StructureCompetition/BinaryForms/ChebChain.lean) 的 `cheb_card` 给出，索引为 $1,\ldots,d-1$。两个严格端点都保留。满 $d$ 个接触的非恒定可行型必是旋转谐波。证明使用有序弧上接触链的唯一性，绕开原稿中的复直线和解析延拓。
5. [CodimensionOne](../StructureCompetition/BinaryForms/CodimensionOne.lean) 进一步只需平衡、非恒定和 $d-1$ 个接触，就推出 $d=3$ 且为双轴。再用三次改善排除局部极大。这个推论没有预设所有临界根实且单。此包核对到余维一命题及 §1 正常形，未据此声称同篇 §§2–5 的最高频系数上界、少量不活跃方向的定量排除或外侧逆函数估计。二次与三次速率限于实对称二元型的 Bombieri 扰动。

## 冷编译、重放与公理

沿用[初次独立复验](BINARY_FORMS_BLIND.zh.md) 的环境和命令，另建空目录，复制冻结的 151 源和三份工程配置，重验九项第三方源提交及已跟踪文件状态。Lean 4.37.1 取 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib 取 `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。拓扑序单线程 `--trust=0` 编译，警告视为错误，两种自动隐式参数均禁用。全部通过源码禁用项扫描。上批 120 源的 360 个对象逐字节重现，核对其 120 个既有独立重放日志，新增 31 源逐件 `leanchecker -v`。前后 453 个对象摘要映射一致。

`import all` 后对每条常量同时跑 `collectAxioms` 与 `#print axioms`，逐名核对。源码具名证明按模块、行号、名称匹配。旧 1172 条记录无变化，全部 819 个具名证明可只从 `CodimensionOne` 导入后逐一打印。新增六项外部重述均另行打印，独立编译重放通过。下表三公理指 `propext`、`Classical.choice`、`Quot.sound`。819 个具名证明与六项外部检验的依赖均恰为该三项。

|范围|常量|定理常量|源码具名|三公理|仅 propext|propext、Quot.sound|无公理|
|---|---:|---:|---:|---:|---:|---:|---:|
|原 120|1172|1002|705|1098|59|4|11|
|新增 31|217|195|114|210|7|0|0|
|共 151|1389|1197|819|1308|66|4|11|

|对象|SHA-256|
|---|---|
|151 个文件名的 `sha256sum` 排序行|`50799d96826e9c0854f76ebdd22769d8e3c28475aef2e1ec743f89ec9894450e`|
|新增 31 个文件的同格式清单|`1a2dcb08dab4518586848be83b9e46249b00b7509da6ba2617d4ebf802a7a1ee`|
|151 源与三份项目配置的摘要映射|`75c40746c1b2334ee7e4e14849dc1bf80a56b8d11438792bd9dd496e91037010`|
|全部 453 个对象摘要映射|`6cb84108a9f626770334767b3d48d06c6ba3c88d160006b10118ca1fa63f3046`|
|全量审计文件|`9a0ae471800b08965bb2b07c07faa65d6875c14d002ad60603c2ba391a6f0afb`|
|审计输出|`d48d7f21476d48b1c4e43cdedc6205516d99e9ba6b6725664d801f66b86048f6`|
|直接打印 819 项的文件|`95c56c3176d364d22d2f88bc06ad3518e6d890c853c52bf59612a66ed82e09eb`|
|直接打印结果|`417fc4935054e26fe8e040286d78a3383bb4fb162b850bfeb810bcefa848af51`|
|新增 31 条 `replaying 完整模块名` 排序行|`1dffe9899be71982ca16ac16a85f4d112173b59e079a6c8dade903ce6bc922d7`|
|合并 151 条同格式记录|`015ede8ed740af54b0c7d08f50f280d130b850af94031445d4fdaba0067586cb`|
|下附 `ExternalRates.lean`|`f3e59bb250c2f704299a7e4e46f417da60ff22c31e4993e170379e539ce95d35`|
|外部打印结果|`5d6a39a1021d328f1d204bf42cbf887f3a1d90be83aed9a69ef155e771ac91f7`|
|外部重放输出|`630e20d0edad0cef985366eabe0d2e4edd986695924ae96bb113ac5973e42dca`|

清单按名字字节序排序，LF 结行。摘要映射使用相对 `StructureCompetition/Lean` 的正斜线路径为键，紧凑 JSON 按键排序，无尾换行。可将下段保存为 `ExternalRates.lean`，在单入口闭包编译后单独执行严格编译和 `leanchecker -v ExternalRates`。

```lean
module

public import StructureCompetition.BinaryForms.CodimensionOne

public section
namespace RatesReview
open StructureCompetition.BinaryForms Real Polynomial Set Filter Topology
open scoped Polynomial
variable {d : ℕ} {P : ℝ[X]}

def Orbit (d : ℕ) (P : ℝ[X]) :=
  d=3 ∧ ∃ a b e : ℝ, a≠0 ∧ |e|=1 ∧
    ∀ t, traceForm d P t=a*traceForm 3 (1+X^3) (e*t+b)

theorem quadratic (hd : 3 ≤ d) (hp : P.natDegree ≤ d) (hn : P ≠ 0) :
    (∃ c r : ℝ, 0<c ∧ 0<r ∧ ∀ δ ∈ Ioc (0:ℝ) r, ∃ Q : ℝ[X], Q.natDegree ≤ d ∧ Q≠0 ∧
      bombieri d (Q-P)≤δ ∧ c*δ^2≤ratio d P-ratio d Q) ↔
    ¬LocalMinimum d P ∧ ¬Orbit d P := by
  have eq : CubicException d P ↔ Orbit d P := cubic_exception_iff hp hn
  rw [←eq,←quadratic_iff hd hp hn]
  constructor
  · rintro ⟨c,r,hc,hr,h⟩
    exact ⟨c,hc,Filter.mem_of_superset (Ioc_mem_nhdsGT hr) (fun _ hδ => h _ hδ)⟩
  rintro ⟨c,hc,h⟩
  obtain ⟨r,hr,le⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp h
  exact ⟨c,r,hc,hr,fun _ hδ => le hδ⟩

theorem cubic (hp : P.natDegree ≤ d) (hn : P ≠ 0) (ho : Orbit d P) :
    ∃ c C r : ℝ, 0<c ∧ 0<C ∧ 0<r ∧ ∀ δ ∈ Ioc (0:ℝ) r,
      (∃ Q : ℝ[X], Q.natDegree ≤ d ∧ Q≠0 ∧ bombieri d (Q-P)≤δ ∧
        c*δ^3≤ratio d P-ratio d Q) ∧
      ∀ Q : ℝ[X], Q.natDegree ≤ d → Q≠0 → bombieri d (Q-P)≤δ →
        ratio d P-ratio d Q≤C*δ^3 :=
  exact_cubic hp hn ((cubic_exception_iff hp hn).mpr ho)

theorem diagonal (hp : P.natDegree ≤ 3) (hn : P ≠ 0) {δ : ℝ} (hδ : 0 ≤ δ)
    (hu : δ ≤ 1/2) (h : bombieri 3 (P-(1+X^3)) ≤ δ) :
    ratio 3 (1+X^3)-ratio 3 P ≤ 408*δ^3 := diagonal_upper hp hn hδ hu h

theorem inactive (hd : 3 ≤ d) (hp : P.natDegree ≤ d) :
    (spectral d P=1 ∧ Nonconstant d P ∧ (critical d P).ncard=d ∧
      (contacts d P).ncard+1=d) ↔
    ∃ s a b : ℝ, |a|=1 ∧ cos (π/d)<b ∧ b<1 ∧
      ∀ t, traceForm d P t=a*cos (d*arccos (b*cos (t-s))) := by
  have norm (b : ℝ) (hb : cos (π/d)<b) (hu : b<1) : |b|≤1 := by
    rw [abs_of_pos ((cos_step_pos hd).trans hb)]
    exact hu.le
  constructor
  · intro h
    obtain ⟨s,a,b,ha,hb,hu,eq⟩ := (one_inactive_iff hd).mp ⟨hp,h⟩
    exact ⟨s,a,b,ha,hb,hu,fun t => by rw [eq,trace_scale,cheb_trace _ (norm _ hb hu)]⟩
  rintro ⟨s,a,b,ha,hb,hu,eq⟩
  refine ((one_inactive_iff hd).mpr ⟨s,a,b,ha,hb,hu,?_⟩).2
  exact trace_ext hp ((cheb_form d b s).scale a) (fun t _ => by
    rw [eq,trace_scale,cheb_trace _ (norm _ hb hu)])

theorem saturated (hd : 3 ≤ d) (hp : P.natDegree ≤ d) (hu : spectral d P ≤ 1)
    (hn : Nonconstant d P) (hc : (contacts d P).ncard=d) :
    ∃ a : ℝ, ∀ t, traceForm d P t=cos (a+d*t) := by
  obtain ⟨a,e⟩ := saturated_harmonic hd hp hu hn hc
  exact ⟨a,fun t => by rw [e,wave_trace]⟩

theorem one_less (hd : 3 ≤ d) (hb : Balanced d P) (hn : Nonconstant d P)
    (hc : (contacts d P).ncard+1=d) :
    d=3 ∧ DoubleAxis d P ∧ ¬LocalMaximum d P := by
  obtain ⟨eq,h⟩ := balanced_one_inactive hd hb hn hc
  exact ⟨eq,h,fun hm => no_single_inactive hd hm hn hc⟩

end RatesReview

#print axioms RatesReview.quadratic
#print axioms RatesReview.cubic
#print axioms RatesReview.diagonal
#print axioms RatesReview.inactive
#print axioms RatesReview.saturated
#print axioms RatesReview.one_less
```
