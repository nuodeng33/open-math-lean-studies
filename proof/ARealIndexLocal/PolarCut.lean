module

public import AIndexGrid.Plane
public import ARealIndexLocal.PolarField
public import Mathlib.Order.Interval.Set.Infinite

@[expose] public section
namespace MultiplicationBudget.ARealIndexLocal
open Set
noncomputable section

def polarUnit (p : ℝ × ℝ) : Circle := MultiplicationBudget.AIndexGrid.normalized (⟨p.1,p.2⟩:ℂ)

theorem polar_unit_exp (r a : ℝ) (hr : 0<r) : polarUnit (polar r a)=Circle.exp a := by
  have hz : (⟨r*Real.cos a,r*Real.sin a⟩:ℂ)=(r:ℂ)*(Circle.exp a:ℂ) := by
    apply Complex.ext <;> simp [Circle.coe_exp,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,Complex.mul_re,Complex.mul_im]
  have hne : (⟨r*Real.cos a,r*Real.sin a⟩:ℂ)≠0 := by
    rw [hz]; exact mul_ne_zero (by exact_mod_cast hr.ne') (Circle.coe_ne_zero _)
  apply Circle.ext
  unfold polarUnit polar MultiplicationBudget.AIndexGrid.normalized
  simp [hne]
  rw [hz,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.le,Circle.norm_coe,mul_one]
  field_simp
  exact Circle.coe_exp a

theorem seam_angle_exists (Z : Set (ℝ × ℝ)) (hZ : Z.Finite) :
    ∃ a : ℝ, ∀ r>0, polar r a∉Z ∧ polar r (a+2*Real.pi)∉Z := by
  let D := polarUnit '' Z
  have hD : D.Finite := hZ.image _
  have he : (Circle.exp '' Ioo 0 (2*Real.pi)).Infinite :=
    (Ioo_infinite (by positivity : 0<2*Real.pi)).image
      ((Circle.exp_injOn_Ico (by simp : 2*Real.pi-0≤2*Real.pi)).mono Ioo_subset_Ico_self)
  have hnot : ¬Circle.exp '' Ioo 0 (2*Real.pi) ⊆ D := fun H => he (hD.subset H)
  obtain ⟨x,⟨a,ha,rfl⟩,havoid⟩ := not_subset.mp hnot
  refine ⟨a,fun r hr => ⟨?_,?_⟩⟩
  · intro hz
    exact havoid ⟨polar r a,hz,polar_unit_exp r a hr⟩
  · intro hz
    exact havoid ⟨polar r (a+2*Real.pi),hz,(polar_unit_exp r (a+2*Real.pi) hr).trans (Circle.periodic_exp a)⟩

theorem polar_inj_open_cut (a : ℝ) : InjOn (fun p : ℝ × ℝ => polar p.1 p.2)
    {p | 0<p.1 ∧ p.2∈Ioo a (a+2*Real.pi)} := by
  intro p hp q hq he
  have hr := congrArg rad2 he
  rw [polar_rad _ _ hp.1.le,polar_rad _ _ hq.1.le] at hr
  have ha := congrArg polarUnit he
  rw [polar_unit_exp _ _ hp.1,polar_unit_exp _ _ hq.1] at ha
  have hθ := Circle.exp_injOn_Ico (by linarith : (a+2*Real.pi)-a≤2*Real.pi)
    (Ioo_subset_Ico_self hp.2) (Ioo_subset_Ico_self hq.2) ha
  exact Prod.ext hr hθ
end
end MultiplicationBudget.ARealIndexLocal
