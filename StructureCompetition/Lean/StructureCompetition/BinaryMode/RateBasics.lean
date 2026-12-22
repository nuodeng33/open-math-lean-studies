module

public import StructureCompetition.BinaryMode.ThirdOrder
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Converting differentiable curves to perturbations at every small Frobenius budget. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

variable {m n : ℕ} {T U : Tensor m n}

theorem frobenius_scale (a : ℝ) (T : Tensor m n) :
    frobenius (a • T)=|a| *frobenius T := by
  unfold frobenius
  rw [energy_smul,Real.sqrt_mul (sq_nonneg a),Real.sqrt_sq_eq_abs]

theorem ratio_scale (hn : 0<n) {a : ℝ} (ha : a≠0) (T : Tensor m n) :
    ratio (a • T)=ratio T := by
  rw [ratio,ratio,spectral_scale hn,frobenius_scale,Real.norm_eq_abs,
    mul_div_mul_left _ _ (abs_ne_zero.mpr ha)]

theorem spectral_le_operator (hn : 0<n) (T : Tensor m n) : spectral T≤‖T‖ := by
  apply (spectral_le_iff hn T _).mpr
  intro x hx y hy
  simpa only [TensorProduct.norm_tmul,hx,hy,mul_one] using T.le_opNorm (x ⊗ₜ[ℝ] y)

theorem frobenius_operator (hn : 0<n) (T : Tensor m n) :
    frobenius T ≤ Real.sqrt (2*(n:ℝ))*‖T‖ := by
  apply (sq_le_sq₀ (show 0≤frobenius T from Real.sqrt_nonneg _) (by positivity)).mp
  rw [frobenius_sq,mul_pow,Real.sq_sqrt (by positivity)]
  exact (energy_le T).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (spectral_nonneg hn T) (spectral_le_operator hn T) 2) (by positivity))

private theorem curve_op {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : ℝ → E} (hd : DifferentiableAt ℝ A 0) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ t : ℝ in 𝓝 0, ‖A t - A 0‖ ≤ C*‖t-0‖ := by
  obtain ⟨C,hC,h⟩ := hd.isBigO_sub.exists_pos
  exact ⟨C,hC,h.bound⟩

theorem curve_bound (hn : 0<n) {A : ℝ → Tensor m n} (h₀ : A 0=T)
    (hd : DifferentiableAt ℝ A 0) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, frobenius (A t - T) ≤ C*t := by
  obtain ⟨c,hc,h⟩ := curve_op (A := A) hd
  refine ⟨Real.sqrt (2*(n:ℝ))*c,by positivity,?_⟩
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0<t := self_mem_nhdsWithin
  filter_upwards [h.filter_mono nhdsWithin_le_nhds,hp] with t ht ht'
  rw [h₀,sub_zero,Real.norm_eq_abs,abs_of_pos ht'] at ht
  rw [mul_assoc]
  exact (frobenius_operator hn _).trans (mul_le_mul_of_nonneg_left ht (by positivity))

theorem ratio_gain (ht : 0<frobenius T) (hu : 0<frobenius U)
    (hs : spectral T=1) (hf : Feasible U) (hsmall : frobenius U ≤ 2*frobenius T)
    {c : ℝ} (hc : 0≤c) (he : c≤energy U-energy T) :
    ratio U ≤ ratio T-c/(6*frobenius T^3) := by
  have hle : frobenius T*frobenius U*(frobenius T+frobenius U) ≤ 6*frobenius T^3 := by
    calc
      _ ≤ frobenius T*(2*frobenius T)*(frobenius T+2*frobenius T) := by gcongr
      _ = _ := by ring
  have hz : 0 < frobenius T*frobenius U*(frobenius T+frobenius U) := by positivity
  have bound : c/(6*frobenius T^3) ≤ 1/frobenius T-1/frobenius U := by
    refine (div_le_div_of_nonneg_left hc hz hle).trans ?_
    rw [div_le_iff₀ hz]
    apply he.trans_eq
    rw [←frobenius_sq U,←frobenius_sq T]
    field_simp
    ring
  rw [ratio,ratio,hs]
  exact (div_le_div_of_nonneg_right hf hu.le).trans (by linarith only [bound])

def CubicImprovement (T : Tensor m n) : Prop :=
  ∃ c δ₀ : ℝ, 0<c ∧ 0<δ₀ ∧ ∀ δ ∈ Set.Ioo (0:ℝ) δ₀, ∃ U : Tensor m n,
    U≠0 ∧ frobenius U=frobenius T ∧ frobenius (U-T)≤δ ∧ ratio U≤ratio T-c*δ^3

theorem curve_budget (hn : 0<n) {A : ℝ → Tensor m n} (h₀ : A 0=T)
    (hd : DifferentiableAt ℝ A 0) {a : ℝ} (ha : 0<a)
    (he : ∀ᶠ t in 𝓝[>] (0:ℝ), A t≠0 ∧ frobenius (A t)=frobenius T ∧
      ratio (A t) ≤ ratio T-a*t^3) : CubicImprovement T := by
  obtain ⟨C,hC,hb⟩ := curve_bound hn h₀ hd
  obtain ⟨r,hr,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (he.and hb)
  change 0<r at hr
  refine ⟨a/C^3,r*C,by positivity,by positivity,fun δ hδ => ?_⟩
  have hm : δ/C ∈ Ioo (0:ℝ) r := ⟨div_pos hδ.1 hC,(div_lt_iff₀ hC).mpr hδ.2⟩
  obtain ⟨⟨hne,ht,hg⟩,hl⟩ := h hm
  exact ⟨A (δ/C),hne,ht,hl.trans_eq (mul_div_cancel₀ _ hC.ne'),hg.trans_eq (by ring)⟩

end
end StructureCompetition.BinaryMode
