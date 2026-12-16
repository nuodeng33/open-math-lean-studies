import ParityChartC2LocalFinal

/-! # One explicit choice of cone constants before shrinking the amplitude. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed

theorem cone_pick_constants {ρ θ C R₀ : ℝ} (hρ : 0 ≤ ρ) (hθ : ρ<θ)
    (hθ' : θ<1) (hC : 0≤C) (hR₀ : 0<R₀) :
    ∃ M H γ ν T ε R : ℝ, 1≤M ∧ 0≤H ∧ 0<γ ∧ 0≤T ∧ ε=1-ν ∧ 0<R ∧ R≤R₀ ∧
      C≤ε*M ∧ γ≤ν-(M*C)*(H*R) ∧ T*H+C≤γ*(H*θ) ∧
      ∀ r ∈ Icc 0 R, ρ+C*r≤T ∧ M*r^2*C≤ε := by
  have htp := hρ.trans_lt hθ
  let γ := (1+ρ/θ)/2
  let ν := (1+γ)/2
  let T := (ρ+γ*θ)/2
  let ε := 1-ν
  have hγ : 0<γ := by dsimp [γ]; positivity
  have hγ' : γ<1 := by dsimp [γ]; linarith [(div_lt_one htp).mpr hθ]
  have hΓ : ρ<γ*θ := by
    apply (div_lt_iff₀ htp).mp
    dsimp [γ]
    linarith [(div_lt_one htp).mpr hθ]
  have hT : 0≤T := by dsimp [T]; positivity
  have hT₁ : ρ<T := by dsimp [T]; linarith only [hΓ]
  have hT₂ : T<γ*θ := by dsimp [T]; linarith only [hΓ]
  have hν : γ<ν := by dsimp [ν]; linarith
  have he : 0<ε := by dsimp [ε,ν]; linarith
  let H := (C+1)/(γ*θ-T)
  have hH : 0<H := div_pos (by linarith) (sub_pos.mpr hT₂)
  have hGrow : T*H+C ≤ γ*(H*θ) := by
    have hEq : H*(γ*θ-T)=C+1 := div_mul_cancel₀ _ (sub_pos.mpr hT₂).ne'
    nlinarith
  let M := max 1 (C/ε)
  have hM : 1≤M := le_max_left _ _
  have hMp : 0<M := zero_lt_one.trans_le hM
  have hCM : C≤ε*M := by
    rw [mul_comm]
    exact (div_le_iff₀ he).mp (le_max_right _ _)
  let r₁ := (T-ρ)/(C+1)
  let r₂ := ε/(M*(C+1))
  let r₃ := (ν-γ)/(M*(C+1)*(H+1))
  have hC' : 0<C+1 := by linarith
  have h₁ : 0<r₁ := div_pos (sub_pos.mpr hT₁) hC'
  have h₂ : 0<r₂ := div_pos he (mul_pos hMp hC')
  have h₃ : 0<r₃ := div_pos (sub_pos.mpr hν) (mul_pos (mul_pos hMp hC') (by linarith))
  let R := min (min (min r₁ r₂) (min r₃ 1)) R₀
  have hR : 0<R := lt_min (lt_min (lt_min h₁ h₂) (lt_min h₃ zero_lt_one)) hR₀
  have hRm : R≤R₀ := min_le_right _ _
  have hr₁ : R≤r₁ := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hr₂ : R≤r₂ := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hr₃ : R≤r₃ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr₀ : R≤1 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hB : γ≤ν-(M*C)*(H*R) := by
    have h₁ := (le_div_iff₀ (mul_pos (mul_pos hMp hC') (by linarith : 0<H+1))).mp hr₃
    have h₂ : M*C*H≤M*(C+1)*(H+1) := by
      gcongr <;> linarith
    have h₄ := mul_le_mul_of_nonneg_left h₂ hR.le
    dsimp only [r₃] at hr₃
    nlinarith
  refine ⟨M,H,γ,ν,T,ε,R,hM,hH.le,hγ,hT,rfl,hR,hRm,hCM,hB,hGrow,?_⟩
  intro r hr
  constructor
  · have hh := (le_div_iff₀ hC').mp (hr.2.trans hr₁)
    nlinarith [hr.1]
  · have hh := (le_div_iff₀ (mul_pos hMp hC')).mp (hr.2.trans hr₂)
    have hsq : r^2≤r := by nlinarith [mul_nonneg hr.1 (sub_nonneg.mpr (hr.2.trans hr₀))]
    have h₄ := mul_le_mul_of_nonneg_left hsq (mul_nonneg hMp.le hC)
    have h₅ := mul_nonneg (mul_nonneg hMp.le hr.1) (show (0:ℝ)≤1 by norm_num)
    nlinarith

#print axioms cone_pick_constants


end MAIS.CoinLine.ParityChart
