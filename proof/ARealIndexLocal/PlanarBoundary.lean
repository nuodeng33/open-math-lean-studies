module

public import ARealIndexLocal.PolarField

@[expose] public section
namespace MultiplicationBudget.ARealIndexLocal
open AQuadric Set Filter Topology
open MultiplicationBudget.ARealIndex.Sphere
open MultiplicationBudget.ARealIndex
noncomputable section
set_option maxRecDepth 4096

theorem boundary_gradient (F : (ℝ × ℝ) → ℝ) (G : ℝ → ℝ → ℝ) (φ : ℝ → ℝ)
    (R θ k : ℝ) (hr : 0<φ R) (hk : k≠0)
    (hF : DifferentiableAt ℝ F (polar (φ R) θ)) (hφ : HasDerivAt φ k R)
    (hR : (fun r => F (polar (φ r) θ)) =ᶠ[𝓝 R] (fun r => G r θ))
    (hθ : ∀ t, F (polar (φ R) t)=G R t) :
    planeField F (polar (φ R) θ)=rotatePair θ
      (deriv (fun r => G r θ) R/k,deriv (G R) θ/φ R) := by
  have hd : DifferentiableAt ℝ (fun s => F (polar s θ)) (φ R) :=
    hF.comp (φ R) (polar_r_deriv (φ R) θ).differentiableAt
  have H := hd.hasDerivAt.comp R hφ
  have he : deriv (fun r => G r θ) R = deriv (fun s => F (polar s θ)) (φ R)*k :=
    hR.deriv_eq.symm.trans H.deriv
  rw [polar_gradient F _ _ hr hF,he,mul_div_cancel_right₀ _ hk,show (fun t => F (polar (φ R) t))=G R from funext hθ]

variable (d : Input ℝ)

theorem endρ_derivative (R : ℝ) (h : |eta d|<R^2) :
    HasDerivAt (endρ d) (R/(2*endρ d R)) R := by
  have H : HasDerivAt (fun r : ℝ => (r^2+eta d)/2) R R := by
    have H := (((hasDerivAt_id R).pow 2).add_const (eta d)).div_const 2
    convert H using 1
    all_goals norm_num [id_eq]
  exact H.sqrt (ne_of_gt (by linarith [neg_abs_le (eta d)]))

theorem endρ_pos (R : ℝ) (h : |eta d|<R^2) : 0<endρ d R :=
  Real.sqrt_pos.2 (by linarith [neg_abs_le (eta d)])

theorem endX_derivative (σ R : ℝ) (h : |eta d|<R^2) :
    HasDerivAt (endX d σ) (σ*R/(2*Real.sqrt ((R^2-eta d)/2))) R := by
  have H : HasDerivAt (fun r : ℝ => (r^2-eta d)/2) R R := by
    have H := (((hasDerivAt_id R).pow 2).sub_const (eta d)).div_const 2
    convert H using 1
    all_goals norm_num [id_eq]
  have HH := (H.sqrt (ne_of_gt (by linarith [le_abs_self (eta d)]))).const_mul σ
  unfold endX
  convert HH using 1
  ring

theorem end_eventual (R : ℝ) (hR : 0<R) (hb : |eta d|<R^2) :
    ∀ᶠ s in 𝓝 R, 0<s ∧ |eta d|<s^2 := by
  have h1 : ∀ᶠ s in 𝓝 R, 0<s := Ioi_mem_nhds hR
  have h2 : ∀ᶠ s in 𝓝 R, |eta d|<s^2 :=
    ContinuousAt.eventually_lt (continuousAt_const) (by fun_prop) hb
  exact h1.and h2

theorem disk_boundary_gradient (σ R θ : ℝ) (hη : eta d<0) (hR : 0<R) (hb : |eta d|<R^2) :
    planeField (diskPotential d σ) (polar (endρ d R) θ)=rotatePair θ
      ((2*endρ d R/R)*R^3*radial (sphereF d σ) θ (1/R),
        (1/endρ d R)*R^4*dx (sphereF d σ) θ (1/R)) := by
  have hp := endρ_pos d R hb
  have hk : R/(2*endρ d R)≠0 := (div_pos hR (by positivity)).ne'
  have hF := (diskPotential_smooth d σ hη (polar (endρ d R) θ)).differentiableAt (by norm_num)
  have he : (fun r => diskPotential d σ (polar (endρ d r) θ)) =ᶠ[𝓝 R] (fun r => endPotential d σ r θ) :=
    (end_eventual d R hR hb).mono (fun r hr => diskEnd_potential d σ r θ hr.1 hr.2)
  rw [boundary_gradient _ _ _ _ _ _ hp hk hF (endρ_derivative d R hb) he
      (fun t => diskEnd_potential d σ R t hR hb),true_radial d σ R θ hR hb,true_tangent d σ R θ hR hb]
  congr 1
  apply Prod.ext <;> dsimp only
  all_goals field_simp

theorem ring_boundary_gradient (σ m R θ : ℝ) (hσ : σ^2=1) (hη : 0<eta d)
    (hR : 0<R) (hb : |eta d|<R^2) (hm : 0<m+endX d σ R) :
    planeField (ringPotential d m) (polar (m+endX d σ R) θ)=rotatePair θ
      ((2*Real.sqrt ((R^2-eta d)/2)/(σ*R))*R^3*radial (sphereF d σ) θ (1/R),
        (1/(m+endX d σ R))*R^4*dx (sphereF d σ) θ (1/R)) := by
  have hs : σ≠0 := by intro hz; rw [hz] at hσ; norm_num at hσ
  have hsq : 0<Real.sqrt ((R^2-eta d)/2) := Real.sqrt_pos.2 (by linarith [le_abs_self (eta d)])
  have hk : σ*R/(2*Real.sqrt ((R^2-eta d)/2))≠0 :=
    div_ne_zero (mul_ne_zero hs hR.ne') (by positivity)
  have hF := (ringPotential_smooth d m hη (polar (m+endX d σ R) θ)
    (by rw [polar_rad _ _ hm.le]; exact hm)).differentiableAt (by norm_num)
  have hp : ∀ᶠ s in 𝓝 R, 0<m+endX d σ s :=
    ContinuousAt.eventually_lt continuousAt_const
      ((endX_derivative d σ R hb).continuousAt.const_add m) hm
  have he : (fun r => ringPotential d m (polar (m+endX d σ r) θ)) =ᶠ[𝓝 R] (fun r => endPotential d σ r θ) :=
    ((end_eventual d R hR hb).and hp).mono (fun r hr => ringEnd_potential d σ m r θ hσ hr.1.1 hr.1.2 hr.2)
  rw [boundary_gradient _ _ (fun r => m+endX d σ r) _ _ _ hm hk hF
      ((endX_derivative d σ R hb).const_add m) he
      (fun t => ringEnd_potential d σ m R t hσ hR hb hm),true_radial d σ R θ hR hb,true_tangent d σ R θ hR hb]
  congr 1
  apply Prod.ext <;> dsimp only
  all_goals field_simp

end
end MultiplicationBudget.ARealIndexLocal
