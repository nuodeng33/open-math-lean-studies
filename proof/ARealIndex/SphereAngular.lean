module

public import ARealIndex.SphereRadial
public import ARealIndex.SphereLocalSmooth
public import ARealIndexFrame.SphereSeam

@[expose] public section
namespace MultiplicationBudget.ARealIndex.Sphere
open AQuadric Filter Topology
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 400000
variable (d : Input ℝ)

theorem localCos_of_angle (ep θ : ℝ) (hep : ep^2=1) (h : 0<ep*Real.cos θ) :
    localCos ep (Real.sin θ)=Real.cos θ := by
  unfold localCos
  rw [show 1-Real.sin θ^2=Real.cos θ^2 by linarith [Real.sin_sq_add_cos_sq θ]]
  rcases sign_two ep hep with rfl|rfl
  · rw [Real.sqrt_sq (by simpa using h.le),one_mul]
  · have hc : Real.cos θ≤0 := by linarith
    rw [Real.sqrt_sq_eq_abs,abs_of_nonpos hc]
    ring

theorem angular_localF (sg ep θ z : ℝ) (hep : ep^2=1) (h : 0<ep*Real.cos θ) :
    sphereF d sg θ z=localF d sg ep (Real.sin θ) z := by
  unfold sphereF localF localU localW
  rw [localCos_of_angle ep θ hep h]

theorem angular_localRadial (sg ep θ z : ℝ) (hep : ep^2=1) (h : 0<ep*Real.cos θ) :
    radial (sphereF d sg) θ z=radial (localF d sg ep) (Real.sin θ) z := by
  unfold radial dz
  have he : sphereF d sg θ = localF d sg ep (Real.sin θ) := funext fun t =>
    angular_localF d sg ep θ t hep h
  rw [he]

theorem angle_sin_lt (ep θ : ℝ) (h : 0<ep*Real.cos θ) : |Real.sin θ|<1 := by
  have hc : Real.cos θ≠0 := fun hz=>by rw [hz,mul_zero] at h; linarith
  have hs := Real.sin_sq_add_cos_sq θ
  have hsq := sq_pos_of_ne_zero hc
  rw [abs_lt]
  constructor <;> nlinarith [Real.sin_le_one θ,Real.neg_one_le_sin θ]

theorem angular_deriv (sg ep θ z : ℝ) (hep : ep^2=1) (h : 0<ep*Real.cos θ) (hz : near d z) :
    dx (sphereF d sg) θ z=dx (localF d sg ep) (Real.sin θ) z * Real.cos θ ∧
    dx (radial (sphereF d sg)) θ z=dx (radial (localF d sg ep)) (Real.sin θ) z * Real.cos θ := by
  have hs := angle_sin_lt ep θ h
  have hF := localF_smooth d sg ep (Real.sin θ,z) hs hz
  have hA := smooth_radial_at _ _ hF
  have hpos : ∀ᶠ a in 𝓝 θ, 0<ep*Real.cos a :=
    ContinuousAt.eventually_lt continuousAt_const (by fun_prop) h
  have hF' : DifferentiableAt ℝ (fun s => localF d sg ep s z) (Real.sin θ) :=
    by
      change DifferentiableAt ℝ ((fun q : ℝ × ℝ => localF d sg ep q.1 q.2) ∘ (fun s : ℝ => (s,z))) (Real.sin θ)
      exact (hF.differentiableAt (by norm_num)).comp (f:=fun s : ℝ => (s,z)) (Real.sin θ) (by fun_prop : DifferentiableAt ℝ (fun s : ℝ => (s,z)) (Real.sin θ))
  have hA' : DifferentiableAt ℝ (fun s => radial (localF d sg ep) s z) (Real.sin θ) :=
    by
      change DifferentiableAt ℝ ((fun q : ℝ × ℝ => radial (localF d sg ep) q.1 q.2) ∘ (fun s : ℝ => (s,z))) (Real.sin θ)
      exact (hA.differentiableAt (by norm_num)).comp (f:=fun s : ℝ => (s,z)) (Real.sin θ) (by fun_prop : DifferentiableAt ℝ (fun s : ℝ => (s,z)) (Real.sin θ))
  constructor
  · have he : (fun a => sphereF d sg a z)=ᶠ[𝓝 θ] (fun a => localF d sg ep (Real.sin a) z) :=
      hpos.mono fun a ha => angular_localF d sg ep a z hep ha
    unfold dx
    rw [he.deriv_eq]
    exact (hF'.hasDerivAt.comp θ (Real.hasDerivAt_sin θ)).deriv
  · have he : (fun a => radial (sphereF d sg) a z)=ᶠ[𝓝 θ] (fun a => radial (localF d sg ep) (Real.sin a) z) :=
      hpos.mono fun a ha => angular_localRadial d sg ep a z hep ha
    unfold dx
    rw [he.deriv_eq]
    exact (hA'.hasDerivAt.comp θ (Real.hasDerivAt_sin θ)).deriv

end
end MultiplicationBudget.ARealIndex.Sphere
