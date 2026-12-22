# 第十章平移矩阵与共同支撑的独立第四关

基线为研究提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 中 `StructureCompetition/TRANSLATED-MATRICES.md`，SHA-256 `2540275308a4b54452a24c9965f23c8840dce66a3a747c3e21178327f178dac4`。从原文独立提取主定理与各节量词，再读取冻结源码并自行重建。入口为 [Sharper](../StructureCompetition/TranslatedMatrices/Sharper.lean)。复核者独立于作者与第三关。

**结论**　30 源通过空目录冷编译、逐常量公理核对和逐模块内核重放。有限和的三种断言、单阵判据、秩一严格阈值和端点反例、可积族的几乎处处推论均与原文相合。未从该定理推出不同方向必用相同程序，也未将带统一起始时刻的测度结论扩至不受控的奇异极限。

## 从原文到公开接口

1. [Translation](../StructureCompetition/TranslatedMatrices/Translation.lean) 用 $n=N+1$ 个实坐标，行 $j$、列 $i$ 的平移矩阵元为 $\binom ij t^{i-j}$。当 $j>i$ 时二项式为零，故自然数截断减法无影响。[Interpretation](../StructureCompetition/TranslatedMatrices/Interpretation.lean) 证明整条多项式的复合恒等式，包含所有次数 $\ge n$ 的系数为零。`lower_iff` 将二次型形式换回 $T(t)BT(t)^t+(C/t^\kappa)I\succeq0$。下附 `compose`、`decode` 从显式矩阵和普通幂基重建这两处解释。
2. [Mixture](../StructureCompetition/TranslatedMatrices/Mixture.lean) 对每个 $i$ 分别要求存在 $C_i$ 和充分大的时间，所有项只共用指数 $\kappa>0$。$H=\sum_i A_i$，$k=\operatorname{rank}H$。`finite_mixture` 也可用于指定有限子集。外部 `finite` 从逐项显式起始时间推出 $k=0$ 时各项为零，$\kappa>2k$ 时每项秩至多 $2k$ 且两侧垂直于 $H$ 的像时双线性型为零，$\kappa>4k-2$ 时每项正半定且其像中每个向量都能由 $H$ 产生。后一个阈值在实数上减二。两种垂直条件同时使用，未将双线性消失误写成单边核条件。
3. [System](../StructureCompetition/TranslatedMatrices/System.lean) 在实际像空间的首项次数集上作拉格朗日插值。归一化矩阵趋于恒等，行列式最终为单位，逆矩阵也趋于恒等。[Lifts](../StructureCompetition/TranslatedMatrices/Lifts.lean) 控制测试向量 $t^d T(t)^t v(t)$，其中 $v(t)$ 有有限极限。[Positive](../StructureCompetition/TranslatedMatrices/Positive.lean) 在秩 $a>0$ 时取 $d=a-1$，投影误差精确垂直于像，因而 $\kappa>2(a-1)$ 时可取极限得正半定。外部 `single` 用 $A\ne0$ 将截断减法换回实减法。[Sharper](../StructureCompetition/TranslatedMatrices/Sharper.lean) 还证明各首项次数至少 $r$ 时可用 $2(a-1)<\kappa+2r$。
4. [Highest](../StructureCompetition/TranslatedMatrices/Highest.lean) 选最高非零反对角线 $h=i+j$ 的一个元素。第一测试多项式在所有首项次数消失，第二个还在 $0,\ldots,h$ 除 $j$ 外消失，次数上界分别 $k$ 与 $k+h$。[Vanishing](../StructureCompetition/TranslatedMatrices/Vanishing.lean) 修正测试使其精确正交。第二测试除以 $t^h$ 后两者都只需阶 $k$ 的增长控制。[Mixed](../StructureCompetition/TranslatedMatrices/Mixed.lean) 结合极化和余项下界令混合型趋零，与 [Last](../StructureCompetition/TranslatedMatrices/Last.lean) 单独隔出的非零极限矛盾。这一插值证明不需要逐个引入原稿式 (3) 的移动行或其 $O(t^{-1})$ 余项。$k=0$ 可直接沿用补块论证，[Common](../StructureCompetition/TranslatedMatrices/Common.lean) 再以秩零推出矩阵为零。
5. [Ray](../StructureCompetition/TranslatedMatrices/Ray.lean) 在 $k=1$ 时先固定一个非零向量 $v$，再对各项分别给出 $c_i\ge0$ 和 $A_i=c_i vv^t$。此量词次序也由外部 `finite` 逐项逐坐标检查。[Endpoint](../StructureCompetition/TranslatedMatrices/Endpoint.lean) 使用对角矩阵 $(-1,1)$ 与 $(1,0)$，总秩一且两者均满足 $\kappa=2$，第一项非正半定。[Rayleigh](../StructureCompetition/TranslatedMatrices/Rayleigh.lean) 证明其平移形式在实际单位球面取到最小值 $(t^2-\sqrt{t^4+4})/2$，乘 $t^2$ 后趋于 $-1$。外部 `endpoint` 将此极限与同一反例合在一起。
6. [Partial](../StructureCompetition/TranslatedMatrices/Partial.lean) 使用可积且几乎处处非负的 $C(w)$，先固定 $t_0$，再要求几乎处处对所有 $t\ge t_0$ 和所有向量成立。矩阵逐项可积，对称性几乎处处成立。任意可测子集与补集上的两个积分均满足平移下界。[AlmostEverywhere](../StructureCompetition/TranslatedMatrices/AlmostEverywhere.lean) 对有限个补行对及可数稠密向量分别得到共同满测集，二次型连续性补齐全体向量。[Integral](../StructureCompetition/TranslatedMatrices/Integral.lean) 在任意可测空间的有限正测度上结论为几乎处处成立。外部 `measured` 还重述了秩一共用一个非零向量的结论，没有加入分布支撑紧、原子性或参数连续性。

## 独立执行与摘要

新目录仅放入该入口递归导入的 30 份项目源码和 `lean-toolchain`、`lakefile.toml`、`lake-manifest.json`。固定 Lean 4.37.1 `6be762c4573d467cf3159beda61a8e74cc269a36`、mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`，另核对全部九个依赖提交与已跟踪文件状态。`LEAN_PATH` 仅包含新目录、第三方依赖和工具链。单线程按导入次序使用 `lean --trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -Dformat.width=1000000` 逐文件编译。禁用构造扫描通过。每个模块单独执行 `leanchecker -v`，核对完整模块名及重放前后 90 个对象文件。

自行生成 `import all` 检查器遍历项目模块全部常量，按名比较 `collectAxioms` 和 `#print axioms` 的结果。共 248 条常量，202 条定理常量。244 条依赖 `propext`、`Classical.choice`、`Quot.sound`，另四条为 `Conclusions` 及 `Endpoint.least` 所生成的辅助证明，仅用 `propext`。按文件、行号和名称与源码匹配的具名证明共 157 条。仅导入 `Sharper` 后逐名再打印，157 条均依赖三项且与前次一致。下附七条外部证明另计，均通过同一严格编译、公理打印及模块重放。

|对象|SHA-256|
|---|---|
|30 文件按文件名排序的 `sha256sum` 行|`451d3c788ab3d6ee60bbea62accf6ff87ad42cd8ce8d7cb0db98fa1af90a768b`|
|30 模块名到源码摘要的映射|`20b400d7be0fb673720c54a7f1dce196e20ba3822435b5571cd780757c01d304`|
|源码和三项配置的相对路径映射|`5af320535e213cee2bdfa83ea370b6813b90ec491f1d41a99d173c7e42ff44d2`|
|90 个对象的相对路径映射|`390e96a7c3e6bdf0f8c14cf61e46044cd345b06750ff931965eb05f53dba28a0`|
|全量检查器|`2c77825198908c46f159a5f4d5ec53330c33a603e38caefc4483346f2650f507`|
|全量检查结果|`6a14a7255522e56f8ef8ceccc3fdfa52becd1b8c6d865b8300a69662c712eaf8`|
|直接打印 157 个名字的文件|`d8813f5d9a066b67c98c6802c922eac9040334abd4578ac27b075e2aa973f1b9`|
|直接打印结果|`fb434fe049b2e0b08667a9c9a4156334ee60c0f0ab740e14ad5edbd11fb103f3`|
|30 条 `replaying 完整模块名` 排序行|`4685513969e5494c596eda7e3fdc024882782ecc12e5b9d219b563f55f53d4c9`|
|下附 `ExternalTranslated.lean`|`466b17afc5a6757f5410d561f5b64259b6716b42004b0be88a0c4f4948c5bc14`|
|外部打印结果|`e99651dedf3fcf9fefe758f62a5f422b4819fc26ce790da7e36650944369b95f`|
|外部重放结果|`1f91fcd7e5fff6d33c647f5e6f1ad4e460ab76fe364cbac1589513164bb95051`|

映射按键排序，用紧凑 JSON，无尾换行。文本与排序行采用 UTF-8、LF。外部检查可保存为 `ExternalTranslated.lean` 独立严格编译，再运行 `leanchecker -v ExternalTranslated`。

```lean
module

public import StructureCompetition.TranslatedMatrices.Sharper

@[expose] public section
namespace ExternalTranslated
open StructureCompetition.TranslatedMatrices Matrix MeasureTheory Filter Polynomial
open scoped Topology BigOperators
noncomputable section

variable {n : ℕ} {κ : ℝ}

def T (n : ℕ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j i => (i.val.choose j.val:ℝ) * t^(i.val-j.val)

theorem compose (N : ℕ) (t : ℝ) (x : Fin (N+1) → ℝ) :
    (∑ i, monomial i.val ((T (N+1) t *ᵥ x) i)) =
    (∑ i, monomial i.val (x i)).comp (X + C t) :=
  polynomial_translate x t

def estimate (A : Mat n) (κ : ℝ) :=
  ∃ c ≥ (0:ℝ), ∃ t₀ : ℝ, ∀ t ≥ t₀,
    (T n t * A * (T n t)ᵀ + (c/t^κ) • (1 : Mat n)).PosSemidef

lemma decode {A : Mat n} (s : A.IsSymm) (h : estimate A κ) : Lower A κ := by
  obtain ⟨c,hc,t₀,ht⟩ := h
  exact (lower_iff s κ).mpr ⟨c,hc,eventually_atTop.2 ⟨t₀,ht⟩⟩

def statement (B H : Mat n) (κ : ℝ) :=
  (H.rank = 0 → B = 0) ∧
  (2*(H.rank:ℝ) < κ → B.rank ≤ 2*H.rank ∧
    ∀ x y : Fin n → ℝ, (∀ u, x ⬝ᵥ H *ᵥ u = 0) → (∀ u, y ⬝ᵥ H *ᵥ u = 0) →
      x ⬝ᵥ B *ᵥ y = 0) ∧
  (4*(H.rank:ℝ)-2 < κ → B.PosSemidef ∧ ∀ u, ∃ v, H *ᵥ v = B *ᵥ u)

lemma unpack {B H : Mat n} (h : Conclusions B H κ) : statement B H κ := by
  refine ⟨h.1,fun k => ⟨(h.2.1 k).2,?_⟩,fun k => ⟨(h.2.2 k).1,?_⟩⟩
  · intro x y p q
    apply (h.2.1 k).1 x y
    · rintro _ ⟨v,rfl⟩
      exact p v
    rintro _ ⟨v,rfl⟩
    exact q v
  intro u
  exact (h.2.2 k).2 (show B *ᵥ u ∈ support B from ⟨u,rfl⟩)

theorem finite {ι : Type*} [Fintype ι] (A : ι → Mat n)
    (s : ∀ i, (A i).IsSymm) (h : ∀ i, estimate (A i) κ) (pos : 0 < κ) :
    (∀ i, statement (A i) (∑ j, A j) κ) ∧
    ((∑ j, A j).rank = 1 → 2 < κ → ∃ v : Fin n → ℝ, v ≠ 0 ∧
      ∀ i, ∃ c ≥ (0:ℝ), ∀ a b, A i a b = c * (v a * v b)) := by
  have hh := fun i => decode (s i) (h i)
  refine ⟨fun i => unpack (mixture pos s hh i),?_⟩
  intro k hκ
  obtain ⟨v,hv,u⟩ := rank_one hκ s hh k
  refine ⟨v,hv,fun i => ?_⟩
  obtain ⟨c,hc,he⟩ := u i
  exact ⟨c,hc,fun a b => by rw [he];rfl⟩

theorem single {A : Mat n} (s : A.IsSymm) (h : estimate A κ)
    (ha : A ≠ 0) (hk : 2*((A.rank:ℝ)-1) < κ) : A.PosSemidef := by
  have hr := Nat.one_le_iff_ne_zero.mpr (mt zero_rank ha)
  exact positive s (decode s h) (by rwa [Nat.cast_sub hr,Nat.cast_one])

theorem measured {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (A : Ω → Mat n) (pos : 0 < κ) (s : ∀ᵐ w ∂μ, (A w).IsSymm)
    (int : ∀ i j, Integrable (fun w => A w i j) μ)
    (c : Ω → ℝ) (hc : Integrable c μ) (nn : ∀ᵐ w ∂μ, 0 ≤ c w)
    (t₀ : ℝ) (h : ∀ᵐ w ∂μ, ∀ t ≥ t₀,
      (T n t * A w * (T n t)ᵀ + (c w/t^κ) • (1 : Mat n)).PosSemidef) :
    let H : Mat n := Matrix.of fun i j => ∫ w, A w i j ∂μ
    (∀ᵐ w ∂μ, statement (A w) H κ) ∧
    (H.rank = 1 → 2 < κ → ∃ v : Fin n → ℝ, v ≠ 0 ∧
      ∀ᵐ w ∂μ, ∃ b ≥ (0:ℝ), A w = b • vecMulVec v v) := by
  have hu : Uniform μ A κ := by
    refine ⟨c,hc,nn,t₀,?_⟩
    filter_upwards [s,h] with w sw hw
    exact fun t ht => (lower_psd (shift_symm sw t) _).mp (hw t ht)
  exact ⟨(integral_mixture pos int s hu).mono (fun _ h' => unpack h'),
    fun k hκ => integral_rank_one hκ int s hu k⟩

theorem endpoint :
    ∃ B D : Mat 2, B.IsSymm ∧ D.IsSymm ∧ estimate B 2 ∧ estimate D 2 ∧
      (B+D).rank = 1 ∧ ¬ B.PosSemidef ∧
      ∃ ev : ℝ → ℝ, (∀ t, IsLeast {r | ∃ x : Fin 2 → ℝ, x ⬝ᵥ x = 1 ∧
        x ⬝ᵥ (T 2 t * B * (T 2 t)ᵀ) *ᵥ x = r} (ev t)) ∧
        Tendsto (fun t => t^2*ev t) atTop (𝓝 (-1)) := by
  have rev (B : Mat 2) (hs : B.IsSymm) (hb : Lower B 2) : estimate B 2 := by
    obtain ⟨c,hc,he⟩ := (lower_iff hs 2).mp hb
    exact ⟨c,hc,eventually_atTop.mp he⟩
  exact ⟨Endpoint.bad,Endpoint.extra,Endpoint.bad_symm,Endpoint.extra_symm,
    rev _ Endpoint.bad_symm Endpoint.bad_lower,rev _ Endpoint.extra_symm Endpoint.extra_lower,
    Endpoint.total_rank,Endpoint.bad_indefinite,Endpoint.least,Endpoint.exact_min,
    Endpoint.least_asymptotic⟩

#print axioms compose
#print axioms decode
#print axioms unpack
#print axioms finite
#print axioms single
#print axioms measured
#print axioms endpoint

end
end ExternalTranslated
```
