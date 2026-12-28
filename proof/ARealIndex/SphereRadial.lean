module

public import ARealIndex.SphereSmooth
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section
namespace MultiplicationBudget.ARealIndex.Sphere
open AQuadric Filter Topology Set
noncomputable section
set_option maxRecDepth 4096
variable (d : Input ℝ)

theorem inverse_near (R : ℝ) (hR : 0<R) (h : |eta d|<R^2) : near d (1/R) := by
  unfold near
  rw [abs_mul,abs_of_nonneg (sq_nonneg (1/R)),one_div_pow]
  rw [mul_one_div]
  exact (div_lt_iff₀ (sq_pos_of_ne_zero hR.ne')).mpr (by simpa using h)

theorem end_eq (σ R θ : ℝ) (hR : 0<R) (h : |eta d|<R^2) :
    endPotential d σ R θ = R^4*sphereF d σ θ (1/R) := by
  rw [normalized_potential d σ R θ hR h]
  field_simp

theorem true_radial (σ R θ : ℝ) (hR : 0<R) (hb : |eta d|<R^2) :
    deriv (fun r => endPotential d σ r θ) R=R^3*radial (sphereF d σ) θ (1/R) := by
  have hnear := inverse_near d R hR hb
  have hF : DifferentiableAt ℝ (sphereF d σ θ) (1/R) := by
    exact ((sphereF_smooth d σ (θ,1/R) hnear).differentiableAt (by norm_num)).comp
      (1/R) (by fun_prop : DifferentiableAt ℝ (fun z : ℝ => (θ,z)) (1/R))
  have hi : HasDerivAt (fun r : ℝ => 1/r) (-(R^2)⁻¹) R := by
    simpa only [one_div] using hasDerivAt_inv hR.ne'
  have hf := hF.hasDerivAt.comp R hi
  have hprod := ((hasDerivAt_id R).pow 4).mul hf
  have hpos : ∀ᶠ r in 𝓝 R, 0<r := Ioi_mem_nhds hR
  have hbig : ∀ᶠ r in 𝓝 R, |eta d|<r^2 :=
    ContinuousAt.eventually_lt continuousAt_const (by fun_prop) hb
  have he : (fun r => endPotential d σ r θ)=ᶠ[𝓝 R] (fun r => r^4*sphereF d σ θ (1/r)) :=
    (hpos.and hbig).mono (fun r hr => end_eq d σ r θ hr.1 hr.2)
  rw [he.deriv_eq]
  have HH : deriv (fun r => r^4*sphereF d σ θ (1/r)) R=
      4*R^3*sphereF d σ θ (1/R)+R^4*(deriv (sphereF d σ θ) (1/R)*(-(R^2)⁻¹)) := by
    rw [show (fun r => r^4*sphereF d σ θ (1/r)) = id^4 * (fun r => sphereF d σ θ (1/r)) by rfl]
    simpa [Function.comp_def,id_eq] using hprod.deriv
  rw [HH]
  unfold radial dz
  field_simp
  ring

theorem true_tangent (σ R θ : ℝ) (hR : 0<R) (hb : |eta d|<R^2) :
    deriv (endPotential d σ R) θ=R^4*dx (sphereF d σ) θ (1/R) := by
  have hnear := inverse_near d R hR hb
  have hf : DifferentiableAt ℝ (fun t => sphereF d σ t (1/R)) θ :=
    by
      change DifferentiableAt ℝ ((fun q : ℝ × ℝ => sphereF d σ q.1 q.2) ∘ (fun t : ℝ => (t,1/R))) θ
      exact ((sphereF_smooth d σ (θ,1/R) hnear).differentiableAt (by norm_num)).comp
        θ (by fun_prop : DifferentiableAt ℝ (fun t : ℝ => (t,1/R)) θ)
  have he : endPotential d σ R=fun t => R^4*sphereF d σ t (1/R) := funext fun t => end_eq d σ R t hR hb
  rw [he]
  exact (hf.hasDerivAt.const_mul (R^4)).deriv

end
end MultiplicationBudget.ARealIndex.Sphere
