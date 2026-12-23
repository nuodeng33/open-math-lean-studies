# 普通 45 维系数与归一化三次层的独立第四关

研究基线为 `3ffef6aeef231580e742e9387df715ab2098bb6a`，材料为 `MultiplicationBudget/general-degree/NIL-PHYSICAL-44.md` 第 1、4 节及 `NIL-PHYSICAL-44-CHECK.md`。两文件 SHA-256 依次为 `478d079164ecf36a5f0a2e90e52dbbd35d81350e84da436936948c23bb83e001`、`fcd70eadf3a3c2eeb55b0efe21dc59e462682f93cc5e7c9d1377cddb31c7ed1f`。先从原文确定普通坐标、中心和统一量词，再依冻结清单核验 `Physical45` 至 [Fraction](../StructureCompetition/Physical45/Fraction.lean) 的 19 源。复验独立于作者与第三关。

**结论**　通过。任取 $t=X^4+aX^2+bX+c$ 与 $e\in\langle 1,X,X^2,X^4\rangle$，令 $Y_0=t^{11}+e$。对第九项等于 $4$ 的任一三次层 $w$，其极限值在尺度与 39 个活动坐标空间中的任何邻域，都能由一整个普通方向球和统一的双侧去心半径到达。相应普通目标占每个充分小的 45 维欧氏球的一个固定正比例。此处结论是把给定邻域的性质搬回普通坐标。邻域内的实解个数、分界面、两个盒子、因子的相互距离及全部七门原始权重仍需各自证明。

## 方向与消去

1. `four_directions` 外验任意实 $a,b,c$ 与任意非零实尺度下，$\tau^3 X^3t^j$ 在 39 个活动行恰为槽 $4j+3$ 的单位向量，$0\le j\le3$。这些方向已经是普通多项式。
2. 对任意 45 个普通系数 $P$，[Variation](../StructureCompetition/Physical45/Variation.lean) 将首项归一、平移消去 43 次项后的多项式写成 $Y_0+r\,\mathrm{change}(P,r)$。零点处精确等于 $D=P-P_{44}Y_0-P_{43}Y'_0/44$。`exact_free_term` 加验十个 $X^3t^i$ 分量，$i=0$ 时需保留 $-P_{43}e_4/11$。`ten_independent` 给出整组同时右逆，且 $P_{43}=P_{44}=0$。
3. [SignedScale](../StructureCompetition/Physical45/SignedScale.lean) 用实立方根，故两侧都满足 $\tau^3=rD_9^{(3)}/4$。先对归一后目标减去固定中心，再取第 $j$ 项并除以 $\tau^{j\bmod4}$。结果等于 `change` 对应项乘 $4\tau^{3-j\bmod4}/D_9^{(3)}$。当 $D_9^{(3)}\ne0$，此式对方向及半径联合连续，直接给出所需极限。这里无需额外假设原稿各层大 $O$ 的显式常数。

## 统一半径与欧氏体积

[Uniform](../StructureCompetition/Physical45/Uniform.lean) 由联合连续性一次取得方向球、去心半径及上界。`signed` 在任意非零实缩放 $u$ 下核验以 $uX^3w(t)$ 为中心的方向球，对球中全部 $P$ 和全部 $0<|r|<\rho$，同时核验首项、43 次项、逆平移、逆缩放、非零尺度、活动行与 `factors` 上界。[Bounds](../StructureCompetition/Physical45/Bounds.lean) 中 `factors` 只含归一化增量的各行、首项及其倒数、平移幅度和尺度。

[UnitDirections](../StructureCompetition/Physical45/UnitDirections.lean) 将方向收进欧氏单位球，用 `read45` 在欧氏空间和 45 个函数坐标间转换。对正半径 $r$，选定半径为 $\delta$ 的方向球被搬成半径为 $r\delta$ 的普通目标球，因此体积比为 $\delta^{45}$，与 $r$ 无关。`open_fraction` 另验目标确为 44 次，开集体积严格正且有限。`monomial` 把全部中心参数取零，得到 $X^{44}$ 及任意满足条件的极限三次层。

## 复现结果

Lean 4.37.1 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。核查九个依赖的版本与已跟踪状态，扫描禁用构造。空目录按依赖次序执行 `lean --trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -Dformat.width=1000000`，327 源全冷编。308 个上游模块逐项对照已独立重放的日志、源码、924 个对象与全部常量记录。本包 19 模块逐个 `leanchecker -v` 重放。重放前后 981 个对象的摘要相同。

全闭包 5406 条常量、3880 条定理常量、2203 条源码具名证明，其中 2187 条公开。本包 274 条常量、205 条定理常量、85 条公开具名证明。逐项核对 `collectAxioms` 和 `#print axioms`，另从公开入口打印具名证明。本包 245 条常量用三项标准公理，24 条只用 `propext`，5 条未用公理。全闭包依赖均在许可子集内。下附 6 项外部证明已另行严格编译、打印与重放。

|对象|SHA-256|
|---|---|
|19 源按文件名排序的 `sha256sum` 行|`42fec11688534184dfc9ed45c587f4df20f0297989cbb5962ebe91327c909204`|
|本包 19 模块名映射|`4909b3ff8e603e8f9af431125fb350f3ed719e61644b8dad876ca1817c8d94a4`|
|327 源与三项配置的相对路径映射|`1231703a856cc9cdd73510a22b2e35e6569c2ae4cae7ba83aeb720e9dcd4ff7c`|
|981 个对象的相对路径映射|`730707f3d67007ef8cc14d5c80bda0f09d09d1536cfb0b0b5c8e1f112396e7a3`|
|新增 19 条重放行|`129434c4f7406a961085fbd04bbcedefd78dad47638e7d7f5f181cfefa1bef4d`|
|全部 327 条重放行|`cad90845d06dc72d91de7d53a93004f9f1484fe2bc017ecbff329a1387eb45cf`|
|全部常量检查器|`30aac00f482ee3e3b1f4e6a74c2cc00c7e08c608cb1c74f5ec47b132cf2d0e91`|
|全部常量检查结果|`4086ec145463d8718f3661af32d5205a69627b2be62becb781d25dd97c109b45`|
|公开具名证明打印文件|`bdb38b1044a27fd991739575ffb0718974eede5f17841b5bf951eeafbaafa6e6`|
|公开具名证明打印结果|`a42df1d0bb02bc9a13a5abf96462f5ea9c573dcbd03a4e9f302721d25e038eae`|
|逐条记录|`f07765fe0e267142a17a4ec169a9689922cea9e735963b1f4d7ad591a9090d28`|
|下附外部证明文件|`0445937e37aa41747fef39d1b45d372ab349f3ce28dab7ecf79097cbf3e40140`|
|外部证明打印结果|`13fc4d7617d1608aaac9bac7476c5972f448e1b21cce1b0178a7e42f32724c1c`|
|外部证明重放结果|`83bc89ec745616728cd55a695395c41b0b6e7a928aa7730703e49af4b1a34525`|

映射按键排序后使用不含空格和尾换行的紧凑 JSON 计算 SHA-256。重放行按模块名排序，格式为 `replaying 完整模块名`，每行以 LF 结束。下面的外部证明另存为 `ExternalPhysical.lean` 后可单独严格编译并以 `leanchecker -v ExternalPhysical` 重放。

```lean
module

public import StructureCompetition.Physical45.Fraction

@[expose] public section
namespace ExternalPhysical
open StructureCompetition.Physical45 StructureCompetition.IsolatedGaps
open Polynomial Metric Filter Topology MeasureTheory Set
open scoped Polynomial
noncomputable section

theorem four_directions (y : Center) (τ : ℝ) (hτ : τ ≠ 0) (j : Fin 4) :
    ∃ i : Fin 39, slot i = 4*j.val+3 ∧
      ∀ n : Fin 39, active y.a y.b y.c τ (τ^3 • (X^3*y.t^j.val)) n =
        if n = i then 1 else 0 := by
  obtain ⟨eq,i,hi⟩ := four_actual y.a y.b y.c τ j
  refine ⟨i,hi,fun n => ?_⟩
  rw [Center.t,←eq,←hi]
  exact active_inverts _ _ _ hτ n i

theorem exact_free_term (y : Center) (P : Fin 45 → ℝ) (i : Fin 10) :
    y.proj i (make P - P 44 • y.origin - (P 43/44) • derivative y.origin) =
      y.proj i (make P) - if i = 0 then P 43 * y.e₄ / 11 else 0 :=
  y.direction_value P i

theorem ten_independent (y : Center) (w : Fin 10 → ℝ) :
    ∃ P : Fin 45 → ℝ, make P = ∑ j : Fin 10, w j • (y.t^j.val*X^3) ∧
      y.direction P = w ∧ P 43 = 0 ∧ P 44 = 0 :=
  ⟨y.put w,y.put_make w,y.right_inverse w,y.put_high w 43 (by decide),
    y.put_high w 44 (by decide)⟩

theorem signed (y : Center) (w : Cubic) (hw : w 9 = 4)
    (u : ℝ) (hu : u ≠ 0) (S : Set (ℝ × Active)) (openAt : S ∈ 𝓝 (0,nil w)) :
    ∃ ε ρ B : ℝ, 0 < ε ∧ 0 < ρ ∧ 0 < B ∧
      ∀ P ∈ ball (y.put (u • w)) ε, ∀ r : ℝ, 0 < |r| → |r| < ρ →
        y.scale P r ≠ 0 ∧ y.scale P r ^3 = r*y.direction P 9/4 ∧
        1+r*P 44 ≠ 0 ∧ (y.normalize P r).coeff 44 = 1 ∧ (y.normalize P r).coeff 43 = 0 ∧
        lead P r • taylor (-(r*shift P r)) (y.normalize P r) = y.origin + r • make P ∧
        ‖y.factors (P,r)‖ < B ∧
        (y.scale P r,active y.a y.b y.c (y.scale P r) (y.normalize P r)) ∈ S := by
  obtain ⟨ε,ρ,B,hε,hρ,hB,work⟩ := y.prescribed_ball hw hu openAt
  refine ⟨ε,ρ,B,hε,hρ,hB,fun P hp r hr small => ?_⟩
  obtain ⟨g,ne,member⟩ := work P hp r hr small
  obtain ⟨_,high,first⟩ := y.normalized P r g.leading
  exact ⟨ne,y.scale_cube P r,g.leading,high,first,y.undo P r g.leading,g.cap,member⟩

theorem open_fraction (y : Center) (w : Cubic) (hw : w 9 = 4)
    (S : Set (ℝ × Active)) (openAt : S ∈ 𝓝 (0,nil w)) :
    ∃ κ ρ B : ℝ, 0 < κ ∧ 0 < ρ ∧ 0 < B ∧
      ∀ r : ℝ, 0 < r → r < ρ →
        ∃ U : Set (EuclideanSpace ℝ (Fin 45)), IsOpen U ∧ U ⊆ ball y.center45 r ∧
          0 < volume U ∧ volume U < ⊤ ∧ volume U = ENNReal.ofReal κ*volume (ball y.center45 r) ∧
          ∀ z ∈ U, (make (read45 z)).natDegree = 44 ∧
            ∃ P : Ambient, make (read45 z) = y.origin + r • make P ∧
              y.scale P r ≠ 0 ∧ ‖y.factors (P,r)‖ < B ∧ y.ordinaryPair P r ∈ S := by
  obtain ⟨κ,ρ,B,hk,hρ,hB,works⟩ := y.positive_fraction hw openAt
  refine ⟨κ,ρ,B,hk,hρ,hB,fun r hr small => ?_⟩
  obtain ⟨U,op,live,sub,ratio,each⟩ := works r hr small
  refine ⟨U,op,sub,op.measure_pos volume live,
    lt_of_le_of_lt (measure_mono sub) measure_ball_lt_top,ratio,fun z hz => ?_⟩
  obtain ⟨P,e,g,ne,mem⟩ := each z hz
  have high : (y.raw P r).coeff 44 ≠ 0 := (y.raw_top P r).1.trans_ne g.leading
  exact ⟨by rw [e]; exact natDegree_eq_of_le_of_coeff_ne_zero (y.raw_height P r) high,
    P,e,ne,g.cap,mem⟩

theorem monomial (w : Cubic) (hw : w 9 = 4) (S : Set (ℝ × Active))
    (hs : S ∈ 𝓝 (0,nil w)) :
    ∃ ε ρ B : ℝ, 0 < ε ∧ 0 < ρ ∧ 0 < B ∧
      ∀ P ∈ ball ((Center.mk 0 0 0 0 0 0 0).put w) ε,
      ∀ r : ℝ, 0 < |r| → |r| < ρ →
        let y := Center.mk 0 0 0 0 0 0 0
        y.raw P r = X^44+r • make P ∧ y.scale P r ≠ 0 ∧ y.ordinaryPair P r ∈ S := by
  let y := Center.mk 0 0 0 0 0 0 0
  obtain ⟨ε,ρ,B,hε,hρ,hB,works⟩ := y.prescribed_ball hw (by norm_num : (1:ℝ) ≠ 0) hs
  rw [one_smul] at works
  refine ⟨ε,ρ,B,hε,hρ,hB,fun P hp r hr small => ?_⟩
  have valid := works P hp r hr small
  have key : y.origin = X^44 := by
    simp [Center.origin,Center.free,Center.t,quartic,y,←pow_mul]
  exact ⟨congrArg (· + r • make P) key,valid.2⟩

#print axioms four_directions
#print axioms exact_free_term
#print axioms ten_independent
#print axioms signed
#print axioms open_fraction
#print axioms monomial

end
end ExternalPhysical
```
