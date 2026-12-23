# 第九章二元型临界方向缺失量的独立第四关

基线为研究提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 `StructureCompetition/BINARY-CODIM-ONE.md`，SHA-256 `93baabfcddea3370642b934552bbf665297ee38fa9f71dc1dfcebea06231177b`。先从原稿第 1 至 5 节提取量词和常数，再核验截至 [LogarithmicLoss](../StructureCompetition/BinaryForms/LogarithmicLoss.lean) 的冻结清单。从此前独立重放的 151 个模块增加到 239 个。本次数学审查集中在新增 88 个模块，独立于作者与第三关。

**结论**　新增的多项式恒等式、傅里叶权重、三至五次严格单调性、六次以上的一处缺失排除、式 (9)、(10) 的有限估计和式 (5)、(11) 的两个下极限通过复核。下极限是条件结论，不能据此断言非调和局部极大序列实际存在。此批不计入 `BINARY-ASYMPTOTIC` 或 `BINARY-EFFECTIVE` 的独立证明。

## 原文和形式化接口

1. [ChebIdentity](../StructureCompetition/BinaryForms/ChebIdentity.lean) 从前一批的一处缺失标准形反向得到原稿式 (1)。外部 `factorization` 要求谱范数为一、非恒定、实射影临界方向数为 $d$、接触方向数为 $d-1$，在实际一元系数表示中得到角导数的横截因子及 $\mathrm{radial}(d)-P^2$ 的整多项式分解，剩余二次型中的常数严格为正。次数低于 $d$ 的系数表示也包含在内。
2. [Bernstein](../StructureCompetition/BinaryForms/Bernstein.lean) 在整个谱单位球上逐点证明 $P^2+(P'/d)^2\le1$。利用匹配值和导数的比较波形产生双零点，计数包含射影周期端点。[Parseval](../StructureCompetition/BinaryForms/Parseval.lean) 使用 $d+1$ 个网格点，角频率 $d-2j$。这组频率的非零差均为偶数且绝对值至多 $2d$，可在网格上分离。[RealWeights](../StructureCompetition/BinaryForms/RealWeights.lean) 合并共轭项。常数项保留实数符号，平方后乘以 2，正频率用振幅平方。外部 `modes` 直接检查式 (3) 的归一化 $2^{1-d}$ 及导数加权不等式。
3. [TopTest](../StructureCompetition/BinaryForms/TopTest.lean) 将最高频振幅写作 $a=|P(i)|/2^{d-1}$。`Balanced.top_test` 通过同相位纯调和测试得到 $a\le 2^{1-d}\|P\|_B^2$，并处理 $a=1$ 时等号。`coefficient` 在非调和局部极大条件下得到原稿 $a\le1/(d-3+2/d)$。对 $d\ge6$，[TopExclusion](../StructureCompetition/BinaryForms/TopExclusion.lean) 比较 $b^d$ 与 $27/64$，甚至排除一处缺失下的一阶平衡。三至五次另走 [SmallMonotone](../StructureCompetition/BinaryForms/SmallMonotone.lean) 的严格单调性。`small` 覆盖整个开区间，三次导数的孤立零点没有被假定为严格正。
4. [CriticalFrame](../StructureCompetition/BinaryForms/CriticalFrame.lean) 从一个接触角 $b$ 开始，在 $(b,b+\pi]$ 取全部 $d$ 个临界点，再补左端点统计相邻弧。右端点与左端点是同一射影方向。设 $m$ 为两端都接触的弧数，$r=d-m$，$\ell=d-\#\mathrm{contacts}$。每个非活动端点至多损失两条弧，故 $r\le2\ell$。外部 `products` 从平衡和临界点计数自行取得临界框架及导数乘积恒等式，未把框架存在性列作外加输入。
5. [ArcInterlace](../StructureCompetition/BinaryForms/ArcInterlace.lean) 验证弧内点与左端点的交错乘积至多 $2^m$。[ExtraDirection](../StructureCompetition/BinaryForms/ExtraDirection.lean) 控制其余方向，得到 $B_{d,r}=4\sqrt d(d/2)^{r+1}/(r+1)!$。[FiniteRestriction](../StructureCompetition/BinaryForms/FiniteRestriction.lean) 在 $m\ge2$ 给出 $(2m/\pi d) B_{d,r}^{-r/m}\le a$。外部 `products` 展开阶乘和实幂，特意将 $m\ge2$ 只用于该项。[SquareRootLoss](../StructureCompetition/BinaryForms/SquareRootLoss.lean) 在 $d\ge16$ 得到 $(1-2(\ell/\sqrt d)^2)\log d\le16$，推出式 (5)。
6. 第 5 节的复分析论证通过单位圆盘内的商函数实现。[RatioCover](../StructureCompetition/BinaryForms/RatioCover.lean) 与 [RatioBranches](../StructureCompetition/BinaryForms/RatioBranches.lean) 从多项式方程的实际覆盖构造提升。圆盘可缩，局部单根给出全纯性。[DiskCluster](../StructureCompetition/BinaryForms/DiskCluster.lean) 对有限聚点集证明极限唯一。[RatioPotential](../StructureCompetition/BinaryForms/RatioPotential.lean) 使用 $-\log|B|$，在中心取值 $-(\log a)/d$，在内圆上取平均。[BoundarySlope](../StructureCompetition/BinaryForms/BoundarySlope.lean) 在整弧内部计算径向斜率。[TangentLimit](../StructureCompetition/BinaryForms/TangentLimit.lean) 先作有限细分，再令网格变细，不对端点额外假定可微。最终在 $0<m<d$ 得到
   $$
   \tan(m\pi/(2d))\,(-\log a)/d\le(\pi/(2d))(d-m).
   $$
   利用余角关系即为式 (10)。`products` 用 $0<r<d$ 重述此界，允许 $m=1$，没有套用式 (9) 的 $m\ge2$。若 $r=d$，大量缺失已经给出渐近结论，无需在正切的极点代值。
7. `two_scales` 从最终逐项成立的局部极大、$d$ 个实射影临界方向和非调和假设同时获得
   $$
   \liminf\ell/\sqrt d\ge1/\sqrt2,\qquad
   \liminf\ell/\sqrt{d\log d}\ge1/\pi .
   $$
   对数为自然对数。使用扩展实数保存发散至正无穷的可能性。`balanced_sqrt_loss` 和 `balanced_log_loss` 在上述临界方向数与非调和条件下只用平衡性即可推出二者。两条链均显式提供有限估计。

## 复现结果

空目录从配置及项目源码开始。Lean 4.37.1 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。全部九个依赖核对提交和已跟踪状态。逐文件禁用构造扫描，单线程以 `lean --trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -Dformat.width=1000000` 按导入顺序冷编译 239 模块。原 151 模块分 81、39、31 三批已有独立重放记录。本轮比较每份源码、453 个对象的字节、逐常量记录和每模块重放行，全部相同。新增 88 模块逐个执行 `leanchecker -v`，核对完整模块名。全部 717 个对象前后摘要一致。

以 `import all` 遍历全部常量，逐条对照 `collectAxioms` 和 `#print axioms`，再只从入口导入、按公开名字打印。合计 2236 条常量、1905 条定理常量、1173 条源码具名证明。新增 847 条常量、708 条定理常量、354 条具名证明。新增 733 条使用三项标准公理，110 条仅用 `propext`，2 条用 `propext` 和 `Quot.sound`，2 条不用公理。上游也仅依赖许可子集。下附八条外部证明严格编译、打印和重放，另计。

|对象|SHA-256|
|---|---|
|239 源按文件名排序的 `sha256sum` 行|`58c96d2568d5fa2fc5c897ed806c053bf541cc10809f335a14cd147ec2cde7c9`|
|新增 88 模块名映射|`3993bb5e56b7c4c8c133482127ffb046102e5ed03e47ccfd0221b9ada989cf8d`|
|239 源与三项配置的相对路径映射|`2af66530e47dbbb25c7625ba14b9dc7cde9818131fce3b16957211f2b51e944b`|
|717 个对象的相对路径映射|`b4531cd1b09f487eb6a2a83a4f60c85cc3df9702f0ef80ef33f9d22729e235f3`|
|新增 88 条重放行|`1cc5f8b179cb8a889018fc1763009ea13794922cbecfe3883ce2766995644fcd`|
|合计 239 条重放行|`81eecfe8c6ebe9dbddcbaca39ea122a12ffd3fc3c9f17c569a545c205c574344`|
|全部常量检查器|`77b49ed079f1f9b8fcc3f4d2351e24eef9c1a96b858a637497b8bc7870772b71`|
|全部常量检查结果|`2d2fa8644268c68ca319ddc781801de150457b139f89352d024e6bbac650fd28`|
|公开具名证明打印文件|`3aaac17e85238e282f02f88a197ea522b6b7d9c22f01fb67020a491fdc19dcd3`|
|公开具名证明打印结果|`a417a9651c94b459903ce9955350ec54a5eff3dc55d1c80673ff49e2296719df`|
|逐条记录|`c48951c0a79d6b226c434b41e52d8d05788aceed8487a71c7e168a8e484f5042`|
|下附外部证明文件|`59ea4d633aca982d174e958283d0145af0c9c1a8f2c40736b9de1097249b1e4e`|
|外部证明打印结果|`64904f78b323e26333800b138d86eb675b87edd23e6ef85bf9907a7075d4e9ef`|
|外部证明重放结果|`cd1be8be16c5b0e446c4f678246edb54fa25a67b0c1814c662b64e8c73db9b56`|

映射按键排序后使用不含空格和尾换行的紧凑 JSON 计算 SHA-256。重放行按模块名排序，格式为 `replaying 完整模块名`，每行以 LF 结束。下面的外部证明另存为 `ExternalLoss.lean` 后可单独严格编译并以 `leanchecker -v ExternalLoss` 重放。

```lean
module

public import StructureCompetition.BinaryForms.LogarithmicLoss

@[expose] public section
namespace ExternalLoss
open StructureCompetition.BinaryForms Real Polynomial Set Filter Topology
open scoped Polynomial
noncomputable section

variable {d : ℕ} {P : ℝ[X]}

theorem factorization (hd : 3 ≤ d) (hp : P.natDegree ≤ d) (hu : spectral d P = 1)
    (hn : Nonconstant d P) (hc : (critical d P).ncard = d)
    (ha : (contacts d P).ncard+1 = d) :
    ∃ s ∈ critical d P, ∃ (Q : ℝ[X]) (c : ℝ), Q.natDegree ≤ d-1 ∧ 0<c ∧
      rotor d P = Q*transverse s ∧
      radial d-P^2 = Q^2 * (((d:ℝ)^2)⁻¹ • (transverse s)^2 + c • radial 1) :=
  inactive_identity hd hp hu.le hn hc ha

theorem bounded_derivative (hd : 0 < d) (hp : P.natDegree ≤ d) (hu : spectral d P ≤ 1) :
    ∀ t, traceForm d P t^2+(traceForm d (rotor d P) t/d)^2 ≤ 1 :=
  bernstein hd hp hu

theorem modes (hd : 0 < d) (hp : P.natDegree ≤ d) (hu : spectral d P ≤ 1) :
    ∃ A : ℕ → ℂ,
      (∀ t, traceForm d P t = ∑ j ∈ Finset.range (d/2+1),
        amplitudeAt d A j*cos (phaseAt d A j+mode d j*t)) ∧
      energy d P/2^(d-1) = ∑ j ∈ Finset.range (d/2+1),
        ((if 2*j=d then (2:ℝ) else 1)*amplitudeAt d A j^2)/(d.choose j:ℝ) ∧
      (∑ j ∈ Finset.range (d/2+1), powerAt d A j*(1+(mode d j/d)^2)/2) ≤ 1 := by
  obtain ⟨A,h⟩ := fourier_data hd hp
  exact ⟨A,h.cosines,h.energy_formula hd,h.integrated_real hd hu⟩

theorem coefficient (hd : 3 ≤ d) (h : LocalMaximum d P) (hn : ¬Harmonic d P) :
    ‖Polynomial.aeval Complex.I P‖ / 2^(d-1) ≤ 1/((d:ℝ)-3+2/d) :=
  h.balanced.top_bound hd hn

theorem small (hd : 3 ≤ d) (hu : d ≤ 5) {a b c : ℝ} (ha : |a|=1)
    (hb : cos (π/d)<b) (hc : b<c) (he : c<1) (s : ℝ) :
    energy d (a • cheb d b s) < energy d (a • cheb d c s) :=
  small_increasing hd hu ha s ⟨hb,hc.trans he⟩ ⟨hb.trans hc,he⟩ hc

theorem high (hd : 6 ≤ d) (hp : P.natDegree ≤ d) (hu : spectral d P = 1)
    (hn : Nonconstant d P) (hc : (critical d P).ncard = d)
    (ha : (contacts d P).ncard+1 = d) : ¬Balanced d P :=
  high_single_exclusion hd hp hu.le hn hc ha

theorem products (hd : 3 ≤ d) (hp : Balanced d P) (hc : (critical d P).ncard = d)
    (hn : ¬Harmonic d P) :
    ∃ b : ℝ, ∃ S : Finset ℝ, CriticalFrame d P b S ∧
      (∀ t, |traceForm d (rotor d P) t| =
        (d*topAmplitude d P/2)*∏ x ∈ S, 2*|sin (t-x)|) ∧
      let m := (fullArcs d P b S).card
      let r := d-m
      r ≤ 2*(d-(contacts d P).ncard) ∧
      (2 ≤ m → 2*m/(π*d)*(4*Real.sqrt d*(d/2:ℝ)^(r+1)/(Nat.factorial (r+1):ℝ))^
        (-((r:ℝ)/m)) ≤ topAmplitude d P ∧ topAmplitude d P ≤ 1/((d:ℝ)-3+2/d)) ∧
      (0 < r → r < d → log ((d:ℝ)-3+2/d) ≤ -log (topAmplitude d P) ∧
        -log (topAmplitude d P) ≤ (π*r/2)*tan (π*r/(2*d))) := by
  obtain ⟨form,unit,_⟩ := supporting_iff.mpr hp
  obtain ⟨b,S,h⟩ := make_frame form unit (varies_of_critical (by omega) form hc) hc
  exact ⟨b,S,h,h.product,h.missing.2,h.finite_restriction hd hp hn,fun hr hu =>
    h.exterior_bound hd hp hn (by omega) (by omega)⟩

theorem two_scales {D : ℕ → ℕ} {Q : ℕ → ℝ[X]} (hd : Tendsto D atTop atTop)
    (h : ∀ᶠ i in atTop, LocalMaximum (D i) (Q i) ∧
      (critical (D i) (Q i)).ncard=D i ∧ ¬Harmonic (D i) (Q i)) :
    let v := fun i => ((D i - (contacts (D i) (Q i)).ncard:ℕ):ℝ)
    ((1/Real.sqrt 2:ℝ):EReal) ≤ liminf (fun i => ((v i/Real.sqrt (D i):ℝ): EReal)) atTop ∧
    ((1/π:ℝ):EReal) ≤ liminf
      (fun i => ((v i/Real.sqrt (D i*log (D i)):ℝ):EReal)) atTop := by
  have h' := h.mono fun _ hi => And.intro hi.1.balanced hi.2
  exact ⟨balanced_sqrt_loss hd h',balanced_log_loss hd h'⟩

#print axioms factorization
#print axioms bounded_derivative
#print axioms modes
#print axioms coefficient
#print axioms small
#print axioms high
#print axioms products
#print axioms two_scales

end
end ExternalLoss
```
