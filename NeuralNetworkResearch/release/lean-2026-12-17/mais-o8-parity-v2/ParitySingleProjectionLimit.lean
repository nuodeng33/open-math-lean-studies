import ParitySingleProjected
import ParitySingleNonparallel

/-! Exact original-model curvature interval for any non-geometric
one-tie residual and an unconditional normalized vanishing remainder. -/
noncomputable section
namespace MAIS.CoinLine.Parity.SingleTail
open Filter Mixed Real Finset
open scoped Topology
set_option maxRecDepth 4096

theorem bounded_mul_tends_zero {r f : ℕ → ℝ} {B : ℝ}
    (hr : ∀ᶠ n in atTop, |r n| ≤ B) (hf : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun n => r n*f n) atTop (𝓝 0) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [Real.dist_eq,sub_zero]
  have hlim : Tendsto (fun n => B*|f n|) atTop (𝓝 0) := by
    simpa only [abs_zero,mul_zero] using (hf.abs.const_mul B)
  refine squeeze_zero' (.of_forall fun _ => abs_nonneg _) ?_ hlim
  filter_upwards [hr] with n hn
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right hn (abs_nonneg _)

theorem actual_projected_normal_form {η : ℝ} {Y : ℕ → State} {U : Hidden} {t : Site}
    (he : 0 < η) (he' : η ≤ ηA)
    (hy : motion η Y) (ha0 : ∀ n, a (Y n) ≠ 0)
    (ha : Tendsto (fun n => a (Y n)) atTop (𝓝 0))
    (hu : Tendsto (fun n => u (Y n)) atTop (𝓝 U)) (hAlt : Alternates Y)
    (hql : η/2 < limitQ η U-1) (hqu : limitQ η U < 2)
    (ht : g U t = 0) (huniq : ∀ j, j≠t → g U j≠0) :
    let F := live L U
    let κ := 2-limitQ η U
    let θ := projTheta η κ F t
    let R n := pairReserve η κ (phaseOrientation (Y n)) U t (Y n)
    Tendsto (fun n => (R (n+2)-R n)/amplitude Y n -
      (1-θ*κ)*(η^2*chordSlope η Y n-2*κ)) atTop (𝓝 0) := by
  let F := live L U
  let Q := limitQ η U
  let κ := 2-Q
  let θ := projTheta η κ F t
  let R n := pairReserve η κ (phaseOrientation (Y n)) U t (Y n)
  let B n := projectionBias F t (Y n)
  let J n := curvature η (Y n)-Q
  obtain ⟨l,b,hl,hb,hr⟩ := physical_ratio_bound he he' hy ha0 ha hu hAlt hql hqu
  have hr' : ∀ᶠ n in atTop, |rate Y n| ≤ b := by
    filter_upwards [hr] with n hn
    rw [abs_of_nonneg (hl.le.trans hn.1)]
    exact hn.2
  have hJ : Tendsto J atTop (𝓝 0) := by
    simpa only [J,Q,sub_self] using (curvature_limit η ha hu).sub_const Q
  have hB : Tendsto B atTop (𝓝 0) := projectionBias_limit ha hu ht huniq
  have shift := (tendsto_add_atTop_iff_nat 1).mpr (tendsto_id (x:=atTop))
  have h1 := bounded_mul_tends_zero hr' (hJ.comp shift)
  have h2 := bounded_mul_tends_zero hr' (hB.comp shift)
  have hlim := ((hJ.add h1).const_mul (1-θ*κ)).sub
    ((hB.sub h2).const_mul (θ*η^2))
  have hlim' : Tendsto (fun n => (1-θ*κ)*(J n+rate Y n*J (n+1))-
      θ*η^2*(B n-rate Y n*B (n+1))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,add_zero,sub_zero,mul_zero] using hlim
  apply hlim'.congr'
  exact (actual_projected_residual (t:=t) he hqu hy ha0 hAlt).mono (fun _ h => h.symm)

def GeometricTail (Y : ℕ → State) : Prop :=
  ∃ θ ∈ Set.Ioo (0:ℝ) 1, ∃ C > (0:ℝ),
    ∀ᶠ n in atTop, ∀ j : ℕ, amplitude Y (n+j) ≤ C*θ^j*amplitude Y n

theorem visible_one_tie_exact_window {η : ℝ} {S : State} {U : Hidden} {t : Site}
    (he : 0 < η) (he' : η ≤ ηA) (hv : VisibleEnd η S U)
    (ht : g U t = 0) (huniq : ∀ j, j≠t → g U j≠0) :
    let K0 := size (gradient0 (live L U))
    let K1 := size (gradient0 (insert t (live L U)))
    η^2*min K0 K1 ≤ 2*(2-limitQ η U) ∧
      (GeometricTail (fun n => Z η n S) ∨ 2*(2-limitQ η U) ≤ η^2*max K0 K1) := by
  dsimp only
  constructor
  · rcases single_exponent hv ht huniq with h|h
    · have h' := mul_le_mul_of_nonneg_left
        (min_le_left (size (gradient0 (live L U))) (size (gradient0 (insert t (live L U)))))
        (sq_nonneg η)
      unfold exponent at h
      linarith
    · have h' := mul_le_mul_of_nonneg_left
        (min_le_right (size (gradient0 (live L U))) (size (gradient0 (insert t (live L U)))))
        (sq_nonneg η)
      unfold exponent at h
      linarith
  · by_cases hw : 2*(2-limitQ η U) ≤
        η^2*max (size (gradient0 (live L U))) (size (gradient0 (insert t (live L U))))
    · exact Or.inr hw
    · left
      obtain ⟨hy,ha0,_,ha,hu⟩ := hv.1
      have hql : η/2 < limitQ η U-1 := by
        have hsmall : ηA/2 < 1/((256:ℝ)*L^2) := by norm_num [ηA,L]
        linarith only [he',hsmall,hv.2.2.2.2.2.1]
      have hqu : limitQ η U < 2 := by linarith only [hv.2.2.2.2.2.2.1]
      exact one_tie_reserve_envelope he he' hy ha0 ha hu hv.2.1 hql hqu ht huniq (lt_of_not_ge hw)

theorem geometric_square_budget {Y : ℕ → State} (hg : GeometricTail Y) :
    ∃ D > (0:ℝ), ∀ᶠ n in atTop, ∀ j : ℕ,
      (∑ k ∈ range j, (amplitude Y (n+k))^2) ≤ D*(amplitude Y n)^2 := by
  obtain ⟨θ,hθ,C,hC,H⟩ := hg
  have hθ0 : 0 < θ := hθ.1
  have hθ2 : θ^2 < 1 := by nlinarith only [mul_pos (sub_pos.mpr hθ.2) (show 0<1+θ by linarith)]
  have hGeom (j : ℕ) : (∑ k ∈ range j, (θ^2)^k) ≤ (1-θ^2)⁻¹ := by
    have hEq : (∑ k ∈ range j, (θ^2)^k)*(1-θ^2) = 1-(θ^2)^j := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [sum_range_succ,add_mul,ih,show (θ^2)^(j+1)=(θ^2)^j*(θ^2) from pow_succ (θ^2) j]
        ring
    rw [←one_div]
    refine (le_div_iff₀ (sub_pos.mpr hθ2)).mpr ?_
    rw [hEq]
    exact sub_le_self _ (pow_nonneg (sq_nonneg _) _)
  refine ⟨C^2/(1-θ^2),div_pos (pow_pos hC _) (sub_pos.mpr hθ2),?_⟩
  filter_upwards [H] with n h
  intro j
  calc
    (∑ k ∈ range j, (amplitude Y (n+k))^2) ≤
        ∑ k ∈ range j, (C*θ^k*amplitude Y n)^2 :=
      sum_le_sum (fun k _ => pow_le_pow_left₀ (abs_nonneg _) (h k) 2)
    _ = (∑ k ∈ range j, (θ^2)^k) * (C^2*(amplitude Y n)^2) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro k _
      rw [pow_right_comm θ 2 k]
      ring
    _ ≤ (1-θ^2)⁻¹ * (C^2*(amplitude Y n)^2) :=
      mul_le_mul_of_nonneg_right (hGeom _) (by positivity)
    _ = _ := by rw [div_eq_mul_inv]; ring

theorem projected_coefficient_pos {η κ : ℝ} {F : Finset Site} {t : Site}
    (he : 0 < η) (hk : 0 < κ) (hH : commonTangent F t ≠ 0) :
    0 < 1-projTheta η κ F t * κ := by
  let B := size (commonTangent F t)
  have hB : 0 < B := size_positive hH
  have hh : 0 < η^2*B := mul_pos (pow_pos he _) hB
  have hp : 0 < κ^2+η^2*B := add_pos_of_nonneg_of_pos (sq_nonneg _) hh
  have hEq : (1-projTheta η κ F t * κ)*(κ^2+η^2*B) = η^2*B := by
    change (1-(κ/(κ^2+η^2*B))*κ)*(κ^2+η^2*B)=η^2*B
    field_simp [hp.ne'] <;> ring
  apply pos_of_mul_pos_left (b:=κ^2+η^2*B) _ hp.le
  rwa [hEq]

theorem visible_projected_coefficient_pos {η : ℝ} {S : State} {U : Hidden} {t : Site}
    (he : 0 < η) (hv : VisibleEnd η S U)
    (hE : energy (unpack S) ≤ 47/η) (ht : g U t=0) :
    0 < 1-projTheta η (2-limitQ η U) (live L U) t * (2-limitQ η U) :=
  projected_coefficient_pos he (by linarith only [hv.2.2.2.2.2.2.1])
    (tangent_nonzero _ _ (no_parallel_strict_top ht (hv.2.2.2.2.2.2.2.2 hE)))

#print axioms visible_projected_coefficient_pos
#print axioms actual_projected_normal_form
#print axioms visible_one_tie_exact_window
#print axioms geometric_square_budget

end MAIS.CoinLine.Parity.SingleTail
