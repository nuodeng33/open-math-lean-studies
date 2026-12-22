# BinaryForms 到 Classification 的独立第四关

本次核对通过的主结论是 $d\ge3$ 时实二元齐次型谱范数与 Bombieri 范数之比的局部极小分类、全局最优值及等号判据。非恒定的谱单位球局部极大点有 $d$ 个不同的实射影临界方向，全部单且活跃。局部极大点为最高频谐波或偶数次的正负径向型。谐波恰为全局极大点，径向型在谱单位球上是严格、非全局的局部极大点。

**范围**为 `StructureCompetition.BinaryForms.Classification` 单入口递归导入的 81 个源。起检时的 81 源与结检时 Windows 当前树同名文件逐字节一致。其后同目录已有扩充，下文提及的覆盖边界都限于这 81 个源。复核者没有编写该包，先读固定研究稿，再自行取得入口闭包、检查数学命题、重建和重放。待查集合从源与环境提取，独立于作者的声明表。这是独立模型复核，不代表人类审稿意见。

研究提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的三个输入按 Git 原始字节取 SHA-256。

|原稿|摘要|本次核对|
|---|---|---|
|`StructureCompetition/BINARY-FORMS.md`|`b2af3bd94f0a722f604e6c0664c9cd2348e66a61932a439856b48edde84c224f`|主定理的实根、单性与接触数|
|`StructureCompetition/BINARY-BALANCE.md`|`840f00ec548deb817bbccf6cc4554431e5a4bfcc2a8edfef5e55164fd27a2fe4`|正支撑、唯一性、符号分类及局部极大的定理 2|
|`StructureCompetition/BINARY-CLASSIFICATION.md`|`e6c365db6d6e5c961226886e90a565cd88ea649f26f1b6bcb494d39c5724ff59`|全次数分类、比值、径向严格性、秩一投影及部分速率|

## 数学复核

1. [Core](../StructureCompetition/BinaryForms/Core.lean) 的 `Form d P` 为 $\deg P\le d$。以 $P_j$ 表示系数，`hom` 还原 $\sum_{j=0}^d P_j x^{d-j}y^j$。允许最高几个系数为零是齐次化所需。[Bombieri](../StructureCompetition/BinaryForms/Bombieri.lean) 取 $\sum P_jQ_j/\binom dj$ 为内积，`energy` 为范数平方。对次数受限的型，能量为零当且仅当多项式为零。[Circle](../StructureCompetition/BinaryForms/Circle.lean) 中谱范数取单位圆所有点的绝对值上确界并证明取到。射影角用 $(-\pi/2,\pi/2]$，恰保留竖直方向一次。`hom_vertical`、`antipodal` 和 `affine_or_vertical` 分别控制竖轴、反足奇偶符号及实根计数。
2. [Local](../StructureCompetition/BinaryForms/Local.lean) 让邻域内的 $Q$ 遍历全部允许次数的实型。比值侧排除零，能量侧允许整个谱单位球。邻域取 $\|Q-P\|_B^2<\epsilon$。[Normalize](../StructureCompetition/BinaryForms/Normalize.lean) 的 `normalize_iff` 证明双向归一化，非零使谱范数严格为正。`StrictMaximum` 的严格性在去掉点本身的谱球邻域成立。回到比值时缩放方向恒值，须在模缩放意义下理解严格性。
3. [Support](../StructureCompetition/BinaryForms/Support.lean) 要求谱为一，$S$ 中各角确为活跃方向，权重在 $S$ 上严格为正，等式为 $P=\sum_{s\in S}w_s P(s)\ell_s^d$。初始定义只用接触子集。`Support.mass` 得 $\sum w_s=\|P\|_B^2$，[Balance](../StructureCompetition/BinaryForms/Balance.lean) 给出局部极大到存在支撑和非恒定时的唯一性。`Support.unique` 只要求权重函数在支撑上相同。
4. [RealRoots](../StructureCompetition/BinaryForms/RealRoots.lean) 与 [RootLaw](../StructureCompetition/BinaryForms/RootLaw.lean) 先排除非实共轭根，再计入竖轴与重根。二阶比较用可行扰动和严格能量差，仿射多项式分裂本身不足以推出所有临界角都单。`binary_forms` 同时给出角导数的实射影零集有限、基数恰为 $d$、每个导数为零的实角二阶导数非零及接触数上下界。整数下端为 $(d+2)/2$ 的自然数除法，等于 $\lceil(d+1)/2\rceil$。
5. [SignChoices](../StructureCompetition/BinaryForms/SignChoices.lean) 在一般非恒定平衡型且支撑数 $k\ge3$ 时给出两种符号律。同号须 $d$ 偶且 $2k\le d$，并排除局部极大。交替须 $k\le d$ 且 $d-k$ 偶。辨别末段按反足奇偶性延拓。[CubicExclude](../StructureCompetition/BinaryForms/CubicExclude.lean) 排除小支撑的特殊三次情形，[Saturation](../StructureCompetition/BinaryForms/Saturation.lean) 在局部极大假设下才得到接触集恰为临界集和满支撑。该论证没有把交替本身当作满支撑。
6. [Classification](../StructureCompetition/BinaryForms/Classification.lean) 的 `local_iff`、`global_iff`、`local_nonglobal_iff`、`ratio_classification` 与 `sharp_ratio` 区别谱球和非零比值两个定义域。用 `trace_ext` 核对旋转相位表达，谐波在圆上的轨迹是 $\cos(a+dt)$，径向型是 $\pm1$。平方比值最小为 $2^{1-d}$，等号恰为归一化谐波。$d=2n\ge4$ 的径向型平方比值为 $\binom{2n}n/2^{2n}$。
7. `RankOne` 是单位方向纯幂的实数倍所成锥，含系数零。`projection_nearest` 给出投影为最近点和能量差 $\|P\|_B^2-\|P\|_\infty^2$。下附外部检验的 `nearest_iff` 从平方补全和谱上界补出必要方向。对于非零型，最近系数的绝对值为正。这个判据本身尚未把每个投影识别成独立的环境张量，也未单独证明投影像的基数。
8. `cubic_improvement` 证明对正交双轴、两系数绝对值一的三次型及 $0<\delta\le1$，存在可行 $Q$，距离不超过 $\delta$，能量至少 $2+\delta^3/256$。这是能量改善的单边构造。此入口未给出最佳改善的三次匹配上界，也未给出原稿全部非极值点的二次速率。一般平衡型的等距、等权、所有平衡构造及核范数对偶等号还需要 `StructureCompetition/BINARY-BALANCE.md` §§3–4、6 对应的结果。结论范围不扩展至任意非对称张量扰动。

## 独立执行与复算

本次使用私有空目录，只复制这 81 源及 `lean-toolchain`、`lakefile.toml`、`lake-manifest.json`。`LEAN_PATH` 除该目录外只列出第三方依赖和 Lean 库。Lean 4.37.1 提交 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib 提交 `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。清单 SHA-256 为 `73f3652fd83cfbc77796adecb06d33d43b0cde2ef36cb9beff2ea9d7515b59c4`。对第三方库复用固定版本的构建，九个依赖逐一核对提交和已跟踪文件状态。

从入口的本地 `import` 递归收集，加上 `public import`，按拓扑序逐文件执行 `lean --trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -Dformat.width=1000000 -o 文件.olean 文件.lean`，单线程，无警告。源筛查未命中占位证明、新公理、原生判定、绕过内核、外部替代实现。逐模块执行 `leanchecker -v 完整模块名`，逐行核对 81 个被重放的名字，重放前后核对 243 个 `olean` 相关文件未变。

独立审计文件逐模块 `import all`，遍历 `env.header.moduleData` 中本包的常量。对每条调用 `collectAxioms` 并生成对应的 `#print axioms`，确认结果逐条一致。780 个常量中含 673 个定理常量。732 条依赖 `propext`、`Classical.choice`、`Quot.sound`，40 条仅用 `propext`，1 条用 `propext` 和 `Quot.sound`，7 条无公理。按每个证明的文件、行号和名称匹配到 481 个源码具名证明，再从只导入 `Classification` 的文件直接打印这 481 个名字，全部可见且公理集合均为上述三项。下方七个外部检验单独编译、打印与重放，未计入上述数量。

|复算对象|SHA-256|
|---|---|
|81 个文件按文件名排序的 `sha256sum` 行|`d594d8b915bd3200653e67a5c6749549e552e332ecd036f6de451adab7889edd`|
|同 81 行，路径相对于 `StructureCompetition/Lean`|`05c0bb494935fe386853f62cddaaae3846a31fd1713b78e5339364a05ab52de4`|
|上项加入三份项目配置后按路径重排|`d074ae19bdfa6511c99476bdce7f24c465031655280ca37b8be90e821978b67e`|
|全部 `import all` 审计文件|`2272da0386727d8aae58cc946e14df6dbc16490cb7c748fff8e17adaa295421a`|
|全部常量检查输出|`1e10f3752f2303a23c7a6d7f313ea9f3a4cd4ed1fcc00d290a965f4905958dcc`|
|直接打印 481 条的文件|`ff556d09a59d1db44ac810014ffcec71bad699c11c54978b11134a324e1474b8`|
|打印 481 条的结果|`9c63eecd27e793400406d5c6d2025feda7efc71a97f91da412f797b358b8108c`|
|按模块名排序的 `replaying 完整模块名` 行|`a00795bb74a6685f05aa233266b0180647012990428a27d28d9fb86e4b819493`|
|下方 `ExternalBinary.lean` 原文|`618ad927f394fff85cdb68e1fc3314d0dda7e68e62d53c8502da6219d00f7a42`|
|外部检验打印结果|`6df71e46f8c5397b28b9566d3a797d82559c008ddd0c248350e7f15aecf9914e`|
|外部检验重放输出|`08baa7c2bcde1e1590777648bd33416ae70e7dcd788eae75e2e059e5ce15acb7`|

各行按 UTF-8 和 LF 计，模块及路径用字节序排序。目录后来增加新文件时，须以 `Classification` 递归闭包筛选上述 81 个文件。外部检验作为同一目录中的 `ExternalBinary.lean` 编译后再执行 `leanchecker -v ExternalBinary`。

```lean
module

public import StructureCompetition.BinaryForms.Classification

public section
namespace BinaryReview
open StructureCompetition.BinaryForms Polynomial Real
open scoped Polynomial
variable {d n : ℕ} {P : ℝ[X]} {S : Finset ℝ} {w : ℝ → ℝ}

theorem trace_classification (hd : 3 ≤ d) (hp : P.natDegree ≤ d) (hn : P ≠ 0) :
    (∃ ε : ℝ, 0 < ε ∧ ∀ Q : ℝ[X], Q.natDegree ≤ d → Q ≠ 0 →
      energy d (Q-P) < ε → ratio d P ≤ ratio d Q) ↔
      let A := (spectral d P)⁻¹ • P
      (∃ a : ℝ, ∀ t, traceForm d A t = cos (a+d*t)) ∨
      (∃ m : ℕ, d = 2*m ∧ ((∀ t, traceForm d A t = 1) ∨ (∀ t, traceForm d A t = -1))) := by
  let A := (spectral d P)⁻¹ • P
  have hA : Form d A := Form.scale hp _
  have base : LocalMinimum d P ↔ ∃ ε : ℝ, 0 < ε ∧ ∀ Q : ℝ[X],
      Q.natDegree ≤ d → Q ≠ 0 → energy d (Q-P) < ε → ratio d P ≤ ratio d Q :=
    ⟨fun h => h.2.2, fun h => ⟨hp,hn,h⟩⟩
  rw [←base,ratio_classification hd hp hn]
  constructor
  · rintro (⟨a,eq⟩|⟨m,rfl,h⟩)
    · exact Or.inl ⟨a,fun t => by rw [eq,wave_trace]⟩
    right
    refine ⟨m,rfl,?_⟩
    rcases h with h|h
    · exact Or.inl (fun t => by rw [h,radial_trace])
    exact Or.inr (fun t => by rw [h,trace_neg,radial_trace])
  rintro (⟨a,h⟩|⟨m,rfl,h⟩)
  · exact Or.inl ⟨a,trace_ext hA (wave_form d a) (fun t _ =>
      (h t).trans (wave_trace d a t).symm)⟩
  refine Or.inr ⟨m,rfl,?_⟩
  rcases h with h|h
  · exact Or.inl (trace_ext hA (radial_form m) (fun t _ =>
      (h t).trans (radial_trace m t).symm))
  have neg : Form (2*m) (-radial m) := by simpa using (radial_form m).scale (-1)
  exact Or.inr (trace_ext hA neg (fun t _ => by rw [h,trace_neg,radial_trace]))

theorem nonconstant_roots (hd : 3 ≤ d) (hm : LocalMaximum d P) (hn : Nonconstant d P) :
    (critical d P).Finite ∧ (critical d P).ncard = d ∧ contacts d P = critical d P ∧
    ∀ t, deriv (traceForm d P) t = 0 → deriv (deriv (traceForm d P)) t ≠ 0 := by
  obtain ⟨_,_,h₁,h₂,h₃,_⟩ := binary_forms hd hm hn
  exact ⟨h₁,h₂,hm.all_active hn hd,h₃⟩

theorem support_at_max (hd : 3 ≤ d) (hm : LocalMaximum d P) (hn : Nonconstant d P) :
    ∃ S w, Support d P S w ∧ S.card = d ∧ (S : Set ℝ) = contacts d P ∧
      Pattern d P S (-1) ∧ ∀ T v, Support d P T v → S=T ∧ ∀ t ∈ S, w t = v t := by
  obtain ⟨S,w,h⟩ := hm.balanced
  exact ⟨S,w,h,h.full hm hn hd,(h.all_contacts hm hn hd).symm,
    (h.alternating hd hm hn).2.1,fun _ _ g => h.unique g hn⟩

theorem balanced_patterns (hd : 3 ≤ d) (hs : 3 ≤ S.card) (h : Support d P S w)
    (hn : Nonconstant d P) :
    (Pattern d P S 1 ∧ Even d ∧ 2*S.card ≤ d ∧ ¬ LocalMaximum d P) ∨
    (Pattern d P S (-1) ∧ Even (d-S.card) ∧ S.card ≤ d) := h.alternatives hd hs hn

theorem radial_case (hn : 2 ≤ n) :
    StrictMaximum (2*n) ((1+X^2)^n) ∧ ¬ GlobalMaximum (2*n) ((1+X^2)^n) ∧
    ratio (2*n) ((1+X^2)^n)^2 = (Nat.centralBinom n : ℝ)/2^(2*n) :=
  ⟨(radial_exception hn).1.1,(radial_exception hn).1.2,radial_ratio n⟩

theorem sharp_value (hd : 3 ≤ d) (hp : P.natDegree ≤ d) (hn : P ≠ 0) :
    1/2^(d-1) ≤ ratio d P ^ 2 ∧
    (ratio d P ^ 2 = 1/2^(d-1) ↔ ∃ a, (spectral d P)⁻¹ • P = wave d a) :=
  sharp_ratio hd hp hn

theorem nearest_iff (P : ℝ[X]) (d : ℕ) (t c : ℝ) :
    Nearest d P (c • atom d (cos t) (sin t)) ↔
      |traceForm d P t| = spectral d P ∧ c = traceForm d P t := by
  constructor
  · intro h
    obtain ⟨u,_,hu⟩ := spectral_contact d P
    obtain ⟨hn,eq⟩ := projection_nearest d P hu
    have le := h.2 _ hn.1
    rw [eq,atom_distance d P (cos_sq_add_sin_sq t)] at le
    change energy d P - (traceForm d P t)^2 + (c-traceForm d P t)^2 ≤ _ at le
    have bound := pow_le_pow_left₀ (abs_nonneg _) (trace_le d P t) 2
    rw [sq_abs] at bound
    have he : c = traceForm d P t := by nlinarith
    have hs : |traceForm d P t| = spectral d P := by
      have := spectral_nonneg d P
      have eqsq := sq_abs (traceForm d P t)
      nlinarith [abs_nonneg (traceForm d P t)]
    exact ⟨hs,he⟩
  rintro ⟨hs,rfl⟩
  exact (projection_nearest d P hs).1

end BinaryReview

#print axioms BinaryReview.trace_classification
#print axioms BinaryReview.nonconstant_roots
#print axioms BinaryReview.support_at_max
#print axioms BinaryReview.balanced_patterns
#print axioms BinaryReview.radial_case
#print axioms BinaryReview.sharp_value
#print axioms BinaryReview.nearest_iff
```
