module

public import ARealIndex.SphereSmooth
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.Calculus.Deriv.Shift

@[expose] public section

/- New draft: basic periodicity, angle representation, continuity. The actual fixed
seam still requires the recovered boundary-root analysis; no assumption replaces it. -/
namespace MultiplicationBudget.ARealIndex.Sphere
open AQuadric Filter Topology Set
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 4096

def unitCircle : Set (ℝ × ℝ) := {v | v.1^2+v.2^2=1}
def circlePoint (θ : ℝ) : ℝ × ℝ := (Real.cos θ,Real.sin θ)

theorem angle_of_unit (v : ℝ × ℝ) (hv : v∈unitCircle) : ∃θ, circlePoint θ=v := by
  let w : ℂ := ⟨v.1,v.2⟩
  have hv' : v.1^2+v.2^2=1 := hv
  have hw : ‖w‖=1 := by
    rw [Complex.norm_def]
    change Real.sqrt (v.1*v.1+v.2*v.2)=1
    rw [show v.1*v.1+v.2*v.2=1 by nlinarith,Real.sqrt_one]
  have hwn : w≠0 := by intro h; rw [h,norm_zero] at hw; norm_num at hw
  refine ⟨Complex.arg w,Prod.ext ?_ ?_⟩
  · change Real.cos (Complex.arg w)=v.1
    rw [Complex.cos_arg hwn,hw,div_one]
  · change Real.sin (Complex.arg w)=v.2
    rw [Complex.sin_arg,hw,div_one]

variable (d : Input ℝ)

theorem sphereF_periodic (sg z : ℝ) : Function.Periodic (fun θ => sphereF d sg θ z) (2*Real.pi) := by
  intro θ
  dsimp only
  unfold sphereF
  rw [Real.cos_add_two_pi,Real.sin_add_two_pi]

theorem tangent_periodic (sg z : ℝ) : Function.Periodic (fun θ => dx (sphereF d sg) θ z) (2*Real.pi) := by
  intro θ
  dsimp only
  unfold dx
  rw [←deriv_comp_add_const]
  exact congrArg (fun g : ℝ → ℝ => deriv g θ) (funext (sphereF_periodic d sg z))

theorem radial_periodic (sg z : ℝ) : Function.Periodic (fun θ => radial (sphereF d sg) θ z) (2*Real.pi) := by
  intro θ
  dsimp only
  unfold radial dz
  have he0 : sphereF d sg (θ+2*Real.pi) z=sphereF d sg θ z := sphereF_periodic d sg z θ
  rw [he0]
  have he : sphereF d sg (θ+2*Real.pi)=sphereF d sg θ := funext fun t => sphereF_periodic d sg t θ
  rw [he]

theorem generic_angle_components_cont (f : ℝ → ℝ → ℝ) (z : ℝ)
    (hf : ∀ θ : ℝ, ContDiffAt ℝ 2 (fun q : ℝ × ℝ => f q.1 q.2) (θ,z)) :
    Continuous (fun θ => radial f θ z) ∧ Continuous (fun θ => dx f θ z) := by
  have hA (θ : ℝ) : ContinuousAt (fun θ => radial f θ z) θ := by
    have hA0 : ContinuousAt (fun q : ℝ × ℝ => radial f q.1 q.2) (θ,z) :=
      (smooth_radial_at f (θ,z) (hf θ)).continuousAt
    have hP : ContinuousAt (fun t : ℝ => (t,z)) θ := by fun_prop
    exact hA0.comp (f:=fun t : ℝ => (t,z)) hP
  have hB (θ : ℝ) : ContinuousAt (fun θ => dx f θ z) θ := by
    have hB0 : ContinuousAt (fun q : ℝ × ℝ => dx f q.1 q.2) (θ,z) :=
      (smooth_partials_at f (θ,z) (hf θ)).1.continuousAt
    have hP : ContinuousAt (fun t : ℝ => (t,z)) θ := by fun_prop
    exact hB0.comp (f:=fun t : ℝ => (t,z)) hP
  exact ⟨continuous_iff_continuousAt.mpr hA,continuous_iff_continuousAt.mpr hB⟩

theorem angle_components_cont (sg z : ℝ) (hz : near d z) :
    Continuous (fun θ => radial (sphereF d sg) θ z) ∧ Continuous (fun θ => dx (sphereF d sg) θ z) :=
  generic_angle_components_cont (sphereF d sg) z (fun θ => sphereF_smooth d sg (θ,z) hz)

-- Auxiliary open-neighborhood transport; the missing actual boundary theorem
-- must supply a concrete nonzero witness rather than treating this as fixed_seam.
theorem seam_of_nonzero_boundary (sg θ₀ : ℝ) (h : radial (sphereF d sg) θ₀ 0≠0) :
    ∃ ε : ℝ, 0<ε ∧ ∀ z, |z|<ε →
      radial (sphereF d sg) θ₀ z≠0 ∧ radial (sphereF d sg) (θ₀+2*Real.pi) z≠0 := by
  have hnear : near d 0 := by simp [near]
  have hc : ContinuousAt (fun z => radial (sphereF d sg) θ₀ z) 0 :=
    (smooth_radial_at _ (θ₀,0) (sphereF_smooth d sg (θ₀,0) hnear)).continuousAt.comp
      (by fun_prop : ContinuousAt (fun t : ℝ => (θ₀,t)) 0)
  have hn : ∀ᶠ z in 𝓝 0, radial (sphereF d sg) θ₀ z≠0 :=
    hc.eventually_ne h
  obtain ⟨ε,hε,H⟩ := Metric.eventually_nhds_iff.mp hn
  refine ⟨ε,hε,?_⟩
  intro z hz
  have hh := H (y:=z) (by simpa [Real.dist_eq] using hz)
  exact ⟨hh,by have he : radial (sphereF d sg) (θ₀+2*Real.pi) z=radial (sphereF d sg) θ₀ z := radial_periodic d sg z θ₀; rw [he]; exact hh⟩

end
end MultiplicationBudget.ARealIndex.Sphere
