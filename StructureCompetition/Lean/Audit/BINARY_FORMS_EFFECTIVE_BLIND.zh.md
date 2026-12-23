# 第九章二元型有效门槛与大次数分类的独立第四关

基线为研究提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 `StructureCompetition/BINARY-EFFECTIVE.md` 和 `BINARY-ASYMPTOTIC.md`，SHA-256 分别为 `d78d9726b8bb9974be614204fee47f8b2e16196a28700cceb66ffa0c1c37d74f` 和 `1fa1d15097cfe0d6e7a73047ce4e18cca3f320f4047d3daf691f822b8c06488e`。先读原稿确定量词和常数，再复核冻结清单及 [Asymptotic](../StructureCompetition/BinaryForms/Asymptotic.lean) 的递归闭包。独立于作者与第三关。此前独立核验到 `LogarithmicLoss` 的 239 个模块，本批新增 58 个。

**结论**　$d\ge10^6$ 的带实根条件的局部极大定理、去除该条件后的非恒定分支和归一化比值分类通过复核。`asymptotic_ratio` 由有效估计推出，覆盖渐近稿的分类结论。原稿使用子列与紧致性另作的论证没有在此重演。有效阈值没有最优性断言，亦不排除较低次数成立。

## 量词和几何对象

1. `angular` 在全体实系数多项式 $P$、$\deg P\le d$ 上，直接用 $(-\pi/2,\pi/2]$ 内 $t\mapsto P(\cos t,\sin t)$ 的导数零点数陈述。系数表按 $d$ 次齐次化，次数可小于 $d$，包含竖直方向。角导数与 `rotor` 的迹在每个实点相等。`ncard` 计不同方向，$d>0$ 排除无穷零集的记值零。谱单位球上的局部邻域用 Bombieri 范数平方衡量，任意正半径均可平方或开方。结论为某一实相位 $a$ 满足所有 $t$ 上的 $\cos(a+dt)$，故确为旋转调和型。
2. [Effective](../StructureCompetition/BinaryForms/Effective.lean) 的 `Balanced.effective` 只要求平衡性、$d$ 个临界方向和 $2\,\#\mathrm{contacts}>d$。`balanced` 以每项系数的公式校验相位及组合数。`LocalMaximum.effective` 从局部极大给出平衡性和严格多数接触，`without_roots` 调用前面独立核过的实根定理，将实根数条件换成两个角度的迹不同。若迹恒定则由径向例外单独处理。
3. `ratio_at` 以谱范数除以 Bombieri 范数对任意非零 $P$ 重述双向分类。右边对 $P/\|P\|_\infty$ 给出调和族或 $d=2n$ 且等于 $\pm(1+X^2)^n$。`odd` 直接排除奇数次径向支。`harmonic_global` 覆盖 $d\ge3$ 的谱单位球全局极大。`radial_nonglobal` 检查两个径向符号均为该球上严格局部极大且非全局。比值对非零缩放不变，严格性只用于球上问题。

## 有效估计

- [LargestShare](../StructureCompetition/BinaryForms/LargestShare.lean) 取归一化能量 $\mu=2^{1-d}\|P\|_B^2$ 的最大份额，范围含偶数次常数项，按实振幅计常数项权重为二。对任意并列最大指标 $k$ 都有 $a_k\ge1/(d+1)$ 和 $1/(d+1)\le\mu\binom dk\le2(d+1)$。设 $\beta=(d-2k)/d$，则 $0\le\beta\le1$。
- [CriticalModes](../StructureCompetition/BinaryForms/CriticalModes.lean) 将角导数多项式的偶幂压为次数 $d$，中心模为最高频振幅的一半。[ExponentialLoss](../StructureCompetition/BinaryForms/ExponentialLoss.lean) 将 Harnack 界与尾部组合数界相加，在非调和情形给出 $-\log\mu>d/20$。[HighFrequency](../StructureCompetition/BinaryForms/HighFrequency.lean) 用 $\log\binom dk>49d/1000$ 及熵上界排除 $\beta\ge99/100$。
- [LowExclusion](../StructureCompetition/BinaryForms/LowExclusion.lean) 在 $\beta\le1/48$ 时推出 $\log(\pi d\|P\|_B^2/2)\le26d/100000$。另一方面，严格多数的接触点给出大导数和近垂直区内的接触点。区外数量 $m$ 满足 $280m<d$。[PlaneTests](../StructureCompetition/BinaryForms/PlaneTests.lean) 对每个例外方向作成对中心差分，投影在至少一项移位上为零，精确消去该方向的幂。此处用有限差分取代原稿的高阶微分。[GridWitness](../StructureCompetition/BinaryForms/GridWitness.lean) 以 $513(m+1)$ 个平移选择给投影下界，含 $m=0$。[RadialLower](../StructureCompetition/BinaryForms/RadialLower.lean) 得到径向检验值严格大于 $3\exp(-65d/1000)$，[RadialUpper](../StructureCompetition/BinaryForms/RadialUpper.lean) 在同一点和同一列移位上给出相反的非严格绝对值界。
- [CurvatureBudget](../StructureCompetition/BinaryForms/CurvatureBudget.lean) 沿同一复单位方向比较 $\beta/4,\beta,1$。根在单位圆上的条件给对数插值，右端用能量上界，得到
  $$
  (-\log\beta)\,9d\beta^2/32
   \le(-\log\beta+\log4)\log(2(d+1)^3/\beta).
  $$
  对 $1/48\le\beta\le99/100$，最后的对数可严格换成上界 $47d/10^6$。[InteriorExclusion](../StructureCompetition/BinaryForms/InteriorExclusion.lean) 在 $1/4$ 处分段，分别用因子 2 和 140 证明矛盾。两段均含切分点，大次数的实数估计在 Lean 内完成，无需外部数值证书。

## 复现结果

以空目录复建，Lean 4.37.1 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。核对全部九个依赖的提交和已跟踪文件状态。逐文件扫描禁用构造，单线程按导入次序执行 `lean --trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -Dformat.width=1000000`。297 个模块全部冷编，原 239 个模块分别对照此前 81、39、31、88 个模块的独立重放。每个模块的源码、三份对象字节、常量记录和重放行全部相符。新增 58 个模块逐一执行 `leanchecker -v`。891 个对象重放前后的摘要一致。

`import all` 后逐条比较 `collectAxioms` 和 `#print axioms`，再从入口导入一次，按公开名字核对。总计 2704 条常量、2322 条定理常量和 1403 条公开具名证明。新增 468 条常量、417 条定理常量和 230 条公开具名证明。新增 406 条仅用三项标准公理，56 条仅用 `propext`，6 条不依赖公理。上游也只用许可子集。八条外部证明单独严格编译、打印及重放。

|对象|SHA-256|
|---|---|
|297 源按文件名排序的 `sha256sum` 行|`b8bd689a8ea7b48762977fe36738e8d02b8be2d40889f228fd84acb0d2226bdb`|
|新增 58 模块名映射|`538d46dbfdf89215ffd3275eeef4992f84419f8463ca2d08b02863b9e3141cba`|
|297 源和三项配置的相对路径映射|`8e3708c1a0634196dae23ae8354ad1007a41edc82f09a15d4a8d9d2cc42b9732`|
|891 个对象的相对路径映射|`211794eba2e6a9a0d0bfda0f09080d64ede1ab2d6ad59ce8fb40225350adec14`|
|新增 58 条重放行|`1b7cd73e4e778d068ad751c97dc58e905af578c500d73e8f4ee0537d1153bac6`|
|合计 297 条重放行|`d819d7f7686bd13c7073564fc0cb90716c633503ce88da5776d6ee9e8cb09b38`|
|全部常量检查器|`f3ff384d536673ec77f9f6735dc518279894ae69412652083ceed65fbbc5f86e`|
|全部常量检查结果|`31d8ece4dcc437d1590339a7d0602c1258f4a2f6a1f91f044d60f772af61392d`|
|公开具名证明打印文件|`86e80a5aa12ff408513836d9ec5fec50e579eee4350721742992b4be19809cfe`|
|公开具名证明打印结果|`fd48a2e55ab405cd32e9b924542537e0bd06c4716b8e3a024100e485495407a9`|
|逐条记录|`1d7106216e516a239dae2d75fe166219f291b08b5100641ca8c629a34fa7d0b3`|
|下附外部证明文件|`d212f4b39da2a577f6d086e812e7810042d3383aa0453cbccf94a0953d280fb4`|
|外部证明打印结果|`1e6979057199d6713aa5e8024f9495671fea36af1f2599ba82cc4474503d06d2`|
|外部证明重放结果|`1d69356643a64cdb3daacdd183c278f89a19af27adeafcd4b04ae3e324becf30`|

映射按键排序后使用不含空格和尾换行的紧凑 JSON 计算 SHA-256。重放行按模块名排序，格式为 `replaying 完整模块名`，每行以 LF 结束。下面的外部证明另存为 `ExternalEffective.lean` 后可单独严格编译并以 `leanchecker -v ExternalEffective` 重放。

```lean
module

public import StructureCompetition.BinaryForms.Asymptotic

@[expose] public section
namespace ExternalEffective
open StructureCompetition.BinaryForms Real Polynomial Set Filter
open scoped Polynomial
noncomputable section

variable {d : ℕ} {P : ℝ[X]}

theorem angular (hd : 1000000 ≤ d) (hP : P.natDegree ≤ d)
    (hF : spectral d P ≤ 1)
    (hM : ∃ r : ℝ, 0 < r ∧ ∀ Q : ℝ[X], Q.natDegree ≤ d → spectral d Q ≤ 1 →
      energy d (Q-P) < r → energy d Q ≤ energy d P)
    (hR : {t ∈ Ioc (-(π/2)) (π/2) | deriv (traceForm d P) t = 0}.ncard = d) :
    ∃ a : ℝ, ∀ t, traceForm d P t = cos (a+d*t) := by
  have h : LocalMaximum d P := ⟨hP,hF,hM⟩
  have eq : deriv (traceForm d P) = traceForm d (rotor d P) :=
    funext fun t => (trace_derivative h.1 t).deriv
  rw [eq] at hR
  obtain ⟨a,ha⟩ := h.effective hd hR
  exact ⟨a,by rw [ha];exact wave_trace d a⟩

theorem balanced (hd : 1000000 ≤ d) (hb : Balanced d P)
    (hr : (critical d P).ncard = d) (hc : d < 2*(contacts d P).ncard) :
    ∃ a : ℝ, ∀ j, P.coeff j = cos (a+j*(π/2)) * (d.choose j : ℝ) := by
  obtain ⟨a,rfl⟩ := hb.effective hd hr hc
  exact ⟨a,fun j => wave_coeff d j a⟩

theorem without_roots (hd : 1000000 ≤ d) (h : LocalMaximum d P)
    (s t : ℝ) (hneq : traceForm d P s ≠ traceForm d P t) :
    ∃ a : ℝ, P = wave d a := h.effective_nonconstant hd ⟨s,t,hneq⟩

def Classified (d : ℕ) (P : ℝ[X]) :=
  (∃ a : ℝ, (spectral d P)⁻¹ • P = wave d a) ∨
  ∃ n : ℕ, d = 2*n ∧ ((spectral d P)⁻¹ • P = (1+X^2)^n ∨
    (spectral d P)⁻¹ • P = -(1+X^2)^n)

theorem ratio_at (hd : 1000000 ≤ d) (hp : P.natDegree ≤ d) (hne : P ≠ 0) :
    (∃ r : ℝ, 0 < r ∧ ∀ Q : ℝ[X], Q.natDegree ≤ d → Q ≠ 0 → energy d (Q-P) < r →
      spectral d P / Real.sqrt (energy d P) ≤ spectral d Q / Real.sqrt (energy d Q)) ↔
    Classified d P := by
  constructor
  · exact fun h => (effective_ratio hd hp hne).mp ⟨hp,hne,h⟩
  exact fun h => ((effective_ratio hd hp hne).mpr h).2.2

theorem eventual :
    ∀ᶠ d : ℕ in atTop, ∀ P : ℝ[X], P.natDegree ≤ d → P ≠ 0 →
      (LocalMinimum d P ↔ Classified d P) := asymptotic_ratio

theorem odd (hd : 1000000 ≤ d) (ho : Odd d) (hp : Form d P) (hne : P ≠ 0) :
    LocalMinimum d P ↔ ∃ a : ℝ, (spectral d P)⁻¹ • P = wave d a := by
  rw [effective_ratio hd hp hne]
  exact or_iff_left (fun ⟨n,eq,_⟩ => by obtain ⟨k,e⟩ := ho;omega)

theorem harmonic_global (hd : 3 ≤ d) (a : ℝ) :
    ∀ Q : ℝ[X], Q.natDegree ≤ d → spectral d Q ≤ 1 →
      energy d Q ≤ energy d (wave d a) := (fourier_wave_global hd a).2.2

theorem radial_nonglobal (n : ℕ) (hn : 1000000 ≤ 2*n) (Q : ℝ[X])
    (h : Q = (1+X^2)^n ∨ Q = -(1+X^2)^n) :
    StrictMaximum (2*n) Q ∧ ¬GlobalMaximum (2*n) Q :=
  radial_class (by omega) ⟨n,rfl,h⟩

#print axioms angular
#print axioms balanced
#print axioms without_roots
#print axioms ratio_at
#print axioms eventual
#print axioms odd
#print axioms harmonic_global
#print axioms radial_nonglobal

end
end ExternalEffective
```
