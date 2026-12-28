module

public import ARealIndexFrame.SphereSeamBasics
public import ARealIndex.SphereFourBoundary
public import Mathlib.Order.Interval.Set.Infinite

@[expose] public section
namespace MultiplicationBudget.ARealIndex.Sphere
open AQuadric Set
noncomputable section
variable (d : Input ℝ)

theorem radial_boundary (sg θ : ℝ) :
    radial (sphereF d sg) θ 0=4*boundaryCircleVal d sg (circlePoint θ) := by
  unfold radial sphereF boundaryCircleVal circlePoint Input.homogeneous
  simp

theorem circlePoint_inj : InjOn circlePoint (Icc 0 Real.pi) := by
  intro a ha b hb hab
  exact Real.strictAntiOn_cos.injOn ha hb (congrArg Prod.fst hab)

theorem nonzero_boundary_angle (h : d.General) (sg : ℝ) (hsg : sg^2=1) :
    ∃ θ : ℝ, radial (sphereF d sg) θ 0≠0 := by
  let Z : Set (ℝ × ℝ) := {v | v.1^2+v.2^2=1 ∧ boundaryCircleVal d sg v=0}
  have hZ : Z.Finite := by
    change ({v : ℝ × ℝ | v.1^2+v.2^2=1 ∧ boundaryCircleVal d sg v=0}:Set (ℝ × ℝ)).Finite
    rw [boundary_four_set d h sg hsg]
    exact Set.toFinite _
  have hI : (circlePoint '' Ioo 0 Real.pi).Infinite :=
    (Ioo_infinite Real.pi_pos).image (circlePoint_inj.mono Ioo_subset_Icc_self)
  have H : ¬circlePoint '' Ioo 0 Real.pi ⊆ Z := fun hh => hI (hZ.subset hh)
  obtain ⟨v,⟨θ,_,rfl⟩,hne⟩ := not_subset.mp H
  refine ⟨θ,?_⟩
  intro hz
  rw [radial_boundary] at hz
  have hz' := (mul_eq_zero.mp hz).resolve_left (by norm_num)
  apply hne
  exact ⟨by unfold circlePoint; linarith [Real.sin_sq_add_cos_sq θ],hz'⟩

theorem fixed_seam (h : d.General) (sg : ℝ) (hsg : sg^2=1) :
    ∃ θ₀ ε : ℝ, 0<ε ∧ ∀ z, |z|<ε →
      radial (sphereF d sg) θ₀ z≠0 ∧ radial (sphereF d sg) (θ₀+2*Real.pi) z≠0 := by
  obtain ⟨θ,hθ⟩ := nonzero_boundary_angle d h sg hsg
  obtain ⟨ε,hε,H⟩ := seam_of_nonzero_boundary d sg θ hθ
  exact ⟨θ,ε,hε,H⟩

end
end MultiplicationBudget.ARealIndex.Sphere
