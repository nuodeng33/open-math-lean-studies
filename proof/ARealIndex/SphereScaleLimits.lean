module

public import ARealIndex.SphereScaledSmooth
public import ARealIndex.SphereBoundaryLine

@[expose] public section
namespace MultiplicationBudget.ARealIndex.Sphere
open AQuadric Filter Topology
noncomputable section
variable (d : Input ℝ)

def coeffU (sg ep : ℝ) := d.q*localU d sg ep 0 0*(beta d 0)^3
def constU (sg ep : ℝ) := d.axis*(localU d sg ep 0 0)^3
def coeffW (sg ep : ℝ) := d.p*localW d sg ep 0 0*(beta d 0)^3
def constW (sg ep : ℝ) := d.κ*(localW d sg ep 0 0)^3

theorem coeffU_ne (h : d.General) (sg ep : ℝ) (hu : localU d sg ep 0 0≠0) :
    coeffU d sg ep≠0 ∧ constU d sg ep≠0 :=
  ⟨mul_ne_zero (mul_ne_zero h.q hu) (pow_ne_zero 3 (beta_zero_pos d h.t).ne'),
    mul_ne_zero (mul_ne_zero h.k h.axis) (pow_ne_zero 3 hu)⟩

theorem coeffW_ne (h : d.General) (sg ep : ℝ) (hw : localW d sg ep 0 0≠0) :
    coeffW d sg ep≠0 ∧ constW d sg ep≠0 :=
  ⟨mul_ne_zero (mul_ne_zero h.p hw) (pow_ne_zero 3 (beta_zero_pos d h.t).ne'),
    mul_ne_zero h.k (pow_ne_zero 3 hw)⟩

theorem scaled_deriv_zero (F : ℝ → ℝ → ℝ) (c b : ℝ)
    (h : ∀ y, F 0 y=c*y^3+b/3) (y : ℝ) :
    dz F 0 y=3*c*y^2 := by
  unfold dz
  rw [show F 0=fun y=>c*y^3+b/3 from funext h]
  have D := (((hasDerivAt_id y).pow 3).const_mul c).add_const (b/3)
  convert D.deriv using 1
  all_goals norm_num [id_eq]
  ring

theorem scaled_radial_zero (F : ℝ → ℝ → ℝ) (c b : ℝ)
    (h : ∀ y, F 0 y=c*y^3+b/3) (y : ℝ) :
    radialScaled F 0 y=4*c*y^3+b := by
  rw [radialScaled,scaled_deriv_zero F c b h y,h y]
  ring

theorem scaledSphereU_limits (sg ep y : ℝ) :
    radialScaled (scaledSphereU d sg ep) 0 y=4*coeffU d sg ep*y^3+constU d sg ep ∧
    dz (scaledSphereU d sg ep) 0 y=3*coeffU d sg ep*y^2 :=
  ⟨scaled_radial_zero _ _ _ (scaledSphereU_zero d sg ep) y,
    scaled_deriv_zero _ _ _ (scaledSphereU_zero d sg ep) y⟩

theorem scaledSphereW_limits (sg ep y : ℝ) :
    radialScaled (scaledSphereW d sg ep) 0 y=4*coeffW d sg ep*y^3+constW d sg ep ∧
    dz (scaledSphereW d sg ep) 0 y=3*coeffW d sg ep*y^2 :=
  ⟨scaled_radial_zero _ _ _ (scaledSphereW_zero d sg ep) y,
    scaled_deriv_zero _ _ _ (scaledSphereW_zero d sg ep) y⟩

theorem scaled_radial_smooth_at (F : ℝ → ℝ → ℝ) (p : ℝ × ℝ)
    (h : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => F q.1 q.2) p) :
    ContDiffAt ℝ 1 (fun q : ℝ × ℝ => radialScaled F q.1 q.2) p := by
  obtain ⟨hx,hz⟩ := smooth_partials_at F p h
  have hf : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => F q.1 q.2) p := h.of_le (by norm_num)
  unfold radialScaled
  fun_prop

end
end MultiplicationBudget.ARealIndex.Sphere
