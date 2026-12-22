# 二阶矩比较后 23 个模块的独立复现

**第四关通过。** 对照 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 [MOMENT-COMPARISON](../../MOMENT-COMPARISON.md) 第 5 节后段和第 6 节。此批从 `Distance` 后的 `Parts` 到 `SmallDefect`，共 23 个实质文件。连同首 29 项与[实投影](REAL_PROJECTION_GROWTH_BLIND.zh.md) 21 项在新输出目录重建。该批已包括实投影、自动幂次界、精确情形及加权缺陷反例。

## 核对数学内容

* 当 \(Z\in M_K\)，最坏单位向量为 \(p\)，令 \(A=Z-pp^t=A_+-A_-\)。`excess_identity` 分出候选迹、\((1+R_K)p^t A_+p\) 和 \(\langle I+Q_p,A_-\rangle\)。若 \(E_K^2\le1/2\)，可控项为 \((1-R_K)\operatorname{tr} A_-\)。只有严格 \(E_K^2<1/2\) 时才以零超额推出 \(A_-=0\)。`optimal_iff` 的有限定向接触混合给出充要条件，`all_covariances` 的均衡协方差另假定 \(E_K>0\)。`inactive_mass` 在端点仍保留带权的非活跃质量估计。没有从端点为零的系数消去负部。
* 原式 (11) 用非负 \(b\)，对每个 \(x\in K\) 要求真实核范数距离不超过 \(b\|x\|^2\)。`Defect.lower` 在全源空间给出的损失为 \(R_K\|\Phi\|_{1\to1}+(1+R_K)b\)，再乘 \(\|x\|^2\)。三元组约化同时保留矩阵、加权缺陷和费用。`Approximates` 先量化每个 \(p\in T\) 和正 \(\epsilon\)，再取任意有限长度、全空间单位输入与非负实权。式 (12) 为严格小于，含 \(\sum w_i b_i\)，没有费用上界。`approximates_iff` 与锥中三元组表述双向等价，`on_closure` 延至闭包。
* 固定精度时利用开邻域和单位球子集闭包的紧性取得统一有限费用。实投影之前的有限描述涵盖全部长度 \(0\le n\le\dim\operatorname{Sym}(F)+2\)，允许空和。核范数测试和诱导范数测试分别完成严格、非严格及等式转换。`semi_mass_le` 对核范数单位球内的全部对称矩阵测试。`semi_tests` 先对测试集作全称量化，每点的三元组见证仍可不同。
* `Generates.envelope` 直接对费用阈值可行性调用 `Semi.power_bound`。`semialgebraic_comparison` 先给定半代数族和半代数单位方向集及 (12)，固定 \(C\ge1,\ a\in\mathbb N\)，再量化两锥、控制条件和测试集内一个最坏方向。对所有 \(0<\epsilon\le1\) 有 \(E_L^2\le\epsilon+C\epsilon^{-a}R_K\)。若 \(E_K^2\le1/2\)，则 \(E_L\le\sqrt{1+C}\,2^{1/(2+2a)} E_K^{1/(1+a)}\)。精度减半产生的 \(2^a\) 已并入 \(C\)。常数对两锥统一，前提仍显式要求测试集内有最坏方向才能实例化。
* `semialgebraic_exact` 使用 \(\overline{\bigcup_C\operatorname{within}(B,C)}\)。允许逼近时费用发散。通过谱分解将精确映射作用于一般半正定输入的有限和转成零缺陷的单位输入表示。目标空间平凡时单独处理空球。
* 反例取整条实直线与平面两坐标轴的并。源误差为零，目标误差平方 \(1/2\)。`tiny t p` 取迹后乘 \(tpp^t\)，其中 \(t>0,\ \|p\|=1\)。诱导范数与允许缺陷均为 \(t\)。取权 \(1/t\) 可精确生成 \(pp^t\)，同时不加权的 \(t\) 可任意小。每个有限和的迹等于加权缺陷总和，故残差核范数与加权缺陷之和至少为 1。这比单纯否定生成性质还给出了统一正下界。

## 复验记录

环境为单线程 Lean 4.37.1 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`，核对锁文件和上游受跟踪源码。程序仅读取独立项目输出、锁定包和 Lean 库。先冷编 21 项实投影与至 `SemiTests` 的 46 项二阶矩，再用相同目录的这些制品续编最后 6 项。共 73 项全部使用 `--trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false` 并逐模块加锁执行 `leanchecker -v`，重放名及工作树字节均复核。公共导入共有 479 条具名证明，全导入有 894 个互异常量、749 个定理常量。逐项 `collectAxioms` 与 `#print axioms` 一致。

|二阶矩范围|具名证明|常量|定理常量|三项公理|仅 `propext`|仅 `propext` 与 `Quot.sound`|
|---|---:|---:|---:|---:|---:|---:|
|全部 52 源|341|645|552|616|18|11|
|后 23 源|108|221|192|206|11|4|
|最后 6 源|30|73|64|71|2|0|

新增清单为 `Automatic Axes Balanced CostTests Covariance Defect Entry ExactData ExactTransfer Excess Mixed NuclearTests Orientation Parts PolynomialTests Power SemiCone SemiTests SmallDefect TraceMap Triple Uniform Weighted`。以 `StructureCompetition/MomentComparison/` 起算，逐行连接小写 SHA-256、两个空格、路径和 LF，按路径排序再求 SHA-256。

|对象|清单摘要|
|---|---|
|至 `Distance` 的 29 项|`ab3280a4972c3b06764817be11ed276be2bb7ccfeb23319f75d26cb6d31beab8`|
|后 23 项|`54b0d8bd766834239609e61174aca941062398ce03b8c417002496285ba4ef81`|
|全部 52 项|`cbf23fa2c6fe8281f5aa02602c6e2928ec27290a35e17a08953040636a83bd18`|
|含实投影的 73 项|`05f5551a64c92bf7cf812dea22ace9f880cf9318b4e476b1853361875f9ece0d`|

## 外部测试源码

文件 `Outside.lean` 的 SHA-256 为 `ef58014f37ef43c9eddeea264bf42a1c3a4bf35d2e22c2813416a6f15876f1a0`。只导入 `SmallDefect`。前两条检验严格开费用条件下的真实增长，后两条分别从自动比较和精确比较直接在 \(\epsilon=1/4\) 导出矛盾。后者对任意满足条件的半代数精确映射族都成立。没有调用 `weighted_fails` 或 `weighted_lower`。四条均按同样的严格选项编译、核验三项标准公理、重放。外部源码不计入项目源数量。

```lean
module
import StructureCompetition.MomentComparison.SmallDefect

open StructureCompetition.RealProjection StructureCompetition.MomentComparison
open Metric
noncomputable section
namespace ExternalCases

def strictPrice (e C : ℝ) : Prop := 0 < e ∧ 1 < e^3*C

theorem strict_price_upper : ∃ (D : ℝ) (n : ℕ), 1 ≤ D ∧
    ∀ e : ℝ, 0 < e → e ≤ 1 → strictPrice e (D/e^n) := by
  apply Semi.power_bound
  · have h1 : IsPoly (fun z : ℝ × ℝ => z.1) := PMap.fst.scalar
    have h2 : IsPoly (fun z : ℝ × ℝ => z.2) := PMap.snd.scalar
    exact h1.positive.and ((IsPoly.const 1).lt ((h1.pow 3).mul h2))
  · intro e d C D h hd hp
    obtain ⟨he,hc⟩ := hp
    have c : 0 < C := by
      by_contra! hn
      exact (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ e^3) hn)) (by linarith)
    exact ⟨he.trans_le h,hc.trans_le (mul_le_mul (pow_le_pow_left₀ he.le h 3) hd c.le
      (pow_nonneg (he.le.trans h) _))⟩
  intro e he
  refine ⟨2/e^3,he,?_⟩
  rw [mul_div_cancel₀ _ (by positivity : e^3 ≠ 0)]
  norm_num

theorem strict_price_needs_cubic (D : ℝ) (n : ℕ) (hd : 1 ≤ D)
    (h : ∀ e : ℝ, 0 < e → e ≤ 1 → strictPrice e (D/e^n)) : 3 ≤ n := by
  have hd' : 0 < D := by linarith
  let e := 1/D
  have he : 0 < e := by unfold e; positivity
  have hl : e ≤ 1 := (div_le_self (by norm_num) hd)
  have hx : 1 < e^3*(D/e^n) := (h e he hl).2
  rw [← mul_div_assoc,lt_div_iff₀ (by positivity),one_mul] at hx
  have eq : e^3*D = e^2 := by
    rw [pow_succ,mul_assoc,show e*D = 1 by exact div_mul_cancel₀ _ hd'.ne',mul_one]
  rw [eq] at hx
  by_contra! hn
  exact (pow_le_pow_of_le_one he.le hl (by omega : n ≤ 2)).not_gt hx

open DefectExample

theorem no_approximation_from_transfer : ¬ Approximates family (sphere 0 1) := by
  intro h
  obtain ⟨C,a,_,hh⟩ := semialgebraic_comparison family_semi
    Set.Subset.rfl semi_sphere h
  obtain ⟨p,hp,hw⟩ := axes.worst
  have hh' := (hh line axes family_controlled p (by rwa [mem_sphere,dist_zero_right]) hw).1
    (1/4) (by norm_num) (by norm_num)
  rw [axes_error,Cone.ratio,line_error] at hh'
  norm_num at hh'

theorem exact_from_line_impossible {B : Set (Sym ℝ →ₗ[ℝ] Sym Plane)}
    (hb : Semi (fun z => z ∈ B)) (ha : Admissible line axes B) :
    ¬ ∀ p : Plane, ‖p‖ = 1 → atom p ∈ closure (⋃ C, within B C) := by
  intro h
  obtain ⟨C,a,_,hh⟩ := semialgebraic_exact hb h
  have hk := (hh line axes ha).1 (1/4) (by norm_num) (by norm_num)
  rw [axes_error,Cone.ratio,line_error] at hk
  norm_num at hk

end ExternalCases
end
```
