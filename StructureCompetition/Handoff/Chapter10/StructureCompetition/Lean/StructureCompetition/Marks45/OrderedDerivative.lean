module

public import StructureCompetition.Marks45.OrderedSmooth

/-!
# The two thirty-nine-dimensional differentials are inverse

NIL-SECANT-44-CHECK.md §1. Use both local inverse identities on
open sets. This avoids having to cancel scalars at a zero position.
-/

@[expose] public section
namespace StructureCompetition.Marks45
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

open scoped ContDiff

theorem strict_open : IsOpen {z : Chart | Strict z} := by
  rw [show {z : Chart | Strict z} =
      {z | 0 < discriminant z} ∩
      ({z | armGuard z (minus z)} ∩ ({z | armGuard z (plus z)} ∩ {z | pivot z.1 ≠ 0})) by
    ext z
    exact strict_iff]
  refine distinct_open.inter (IsOpen.inter ?_ (IsOpen.inter ?_ ?_))
  · unfold armGuard minus discriminant interpolate
    exact isOpen_lt continuous_const (by fun_prop)
  · unfold armGuard plus discriminant interpolate
    exact isOpen_lt continuous_const (by fun_prop)
  unfold pivot shiftU shiftSq
  exact isOpen_ne_fun (by fun_prop) continuous_const

theorem ordered_left {z : Chart} (h : 0 < discriminant z) :
    (fderiv ℝ forget (ordered z)).comp (fderiv ℝ ordered z) = ContinuousLinearMap.id ℝ _ := by
  have he : forget ∘ ordered =ᶠ[𝓝 z] id :=
    (distinct_open.eventually_mem h).mono fun _ hx => forget_ordered hx
  rw [← fderiv_comp z ((forget_smooth (ordered_ascending h)).differentiableAt (by simp))
    ((ordered_smooth h).differentiableAt (by simp)),he.fderiv_eq,fderiv_id]

theorem ordered_right {z : Chart} (h : 0 < discriminant z) :
    (fderiv ℝ ordered z).comp (fderiv ℝ forget (ordered z)) = ContinuousLinearMap.id ℝ _ := by
  have he : ordered ∘ forget =ᶠ[𝓝 (ordered z)] id :=
    (ascending_open.eventually_mem (ordered_ascending h)).mono fun _ hx => ordered_forget hx
  have ho : DifferentiableAt ℝ ordered (forget (ordered z)) := by
    rw [forget_ordered h]
    exact (ordered_smooth h).differentiableAt (by simp)
  have hr := fderiv_comp (ordered z) ho
    ((forget_smooth (ordered_ascending h)).differentiableAt (by simp))
  rw [forget_ordered h,he.fderiv_eq,fderiv_id] at hr
  exact hr.symm

def positionDerivative (z : Chart) (h : 0 < discriminant z) : Chart ≃L[ℝ] Ordered :=
  ContinuousLinearEquiv.ofContinuousLinearMap _ _ (ordered_right h) (ordered_left h)

def coordinateEquiv : (Fin 39 → ℝ) ≃L[ℝ] Chart := coordinates.toContinuousLinearEquiv

end
end StructureCompetition.Marks45
