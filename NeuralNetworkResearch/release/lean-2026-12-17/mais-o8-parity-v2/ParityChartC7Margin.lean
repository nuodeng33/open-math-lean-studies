import ParityChartC2ActualInverse

/-! # The inward affine margin is obtained by making the transverse box large. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed

theorem affine_box_setup {ι : Type} [Finite ι] (mask : ι → Choice)
    (b : OrthonormalBasis (Fin 3) ℝ E3) {s₀ s₁ Xmin : ℝ} (hsn : s₀≤s₁)
    (hq : ∀ s ∈ Icc s₀ s₁, 0<qRay s ∧ qRay s<1) :
    ∃ X ρ cap γ e At : ℝ, Xmin≤X ∧ 0≤X ∧ 0≤ρ ∧ ρ<1 ∧ 1<γ ∧ 0<e ∧
      cap*X+At+cap*e≤X ∧
      (∀ s ∈ Icc s₀ s₁, 0<qRay s ∧ qRay s^2<ρ) ∧
      (∀ s ∈ Icc s₀ s₁, γ≤dilation s-e) ∧
      ∀ a s, s ∈ Icc s₀ s₁ → qRay s^2≤cap ∧ ‖affineTranslation b (mask a) s‖≤At := by
  have hc : Continuous (fun s => qRay s^2) := by unfold qRay;fun_prop
  obtain ⟨s,hs,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨s₀,le_rfl,hsn⟩ hc.continuousOn
  let cap := (1+qRay s^2)/2
  have hc0 : 0<cap := by dsimp [cap]; positivity
  have hq2 : qRay s^2<1 := by nlinarith [(hq s hs).1,(hq s hs).2]
  have hc1 : cap<1 := by dsimp [cap];linarith
  have hcap (t : ℝ) (ht : t ∈ Icc s₀ s₁) : qRay t^2<cap := by
    have h := hm ht
    change qRay t^2≤qRay s^2 at h
    dsimp [cap]
    linarith
  have hc' : 1<cap⁻¹ := (one_lt_inv₀ hc0).mpr hc1
  let γ := (1+cap⁻¹)/2
  have hγ : 1<γ := by dsimp [γ];linarith
  have hγ' : γ<cap⁻¹ := by dsimp [γ];linarith
  let e := (cap⁻¹-γ)/2
  have he : 0<e := by dsimp [e];linarith
  have hg (t : ℝ) (ht : t ∈ Icc s₀ s₁) : γ≤dilation t-e := by
    have h : cap⁻¹≤dilation t := inv_anti₀ (sq_pos_of_pos (hq t ht).1) (hcap t ht).le
    dsimp [e]
    linarith
  let widths := fun a : ι => ‖fixedGradient b (mask a)‖
  obtain ⟨U,hU⟩ := (Set.finite_range widths).bddAbove
  let At := max 0 U+‖fixedGradient b Length827Bridge.full‖
  have hAt : 0≤At := add_nonneg (le_max_left _ _) (norm_nonneg _)
  have ht (a : ι) (t : ℝ) (ht : t ∈ Icc s₀ s₁) :
      ‖affineTranslation b (mask a) t‖≤At := by
    unfold affineTranslation
    apply (norm_sub_le _ _).trans
    apply add_le_add ((hU ⟨a,rfl⟩).trans (le_max_right _ _))
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (hq t ht).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hq t ht).2.le
  let X := max 0 Xmin+(At+cap*e+1)/(1-cap)
  have hec : 0≤(At+cap*e+1)/(1-cap) := div_nonneg (by positivity) (sub_pos.mpr hc1).le
  have hX₀ : max 0 Xmin≤X := le_add_of_nonneg_right hec
  have hMargin : cap*X+At+cap*e≤X := by
    have heq : (1-cap)*X = (1-cap)*max 0 Xmin+(At+cap*e+1) := by
      unfold X
      rw [mul_add,mul_div_cancel₀ _ (sub_pos.mpr hc1).ne']
    nlinarith [mul_nonneg (sub_pos.mpr hc1).le (le_max_left (0:ℝ) Xmin)]
  exact ⟨X,cap,cap,γ,e,At,(le_max_right _ _).trans hX₀,(le_max_left _ _).trans hX₀,hc0.le,hc1,
    hγ,he,hMargin,fun s hz => ⟨(hq s hz).1,hcap s hz⟩,hg,fun a t hz => ⟨(hcap t hz).le,ht a t hz⟩⟩

#print axioms affine_box_setup


end MAIS.CoinLine.ParityChart
