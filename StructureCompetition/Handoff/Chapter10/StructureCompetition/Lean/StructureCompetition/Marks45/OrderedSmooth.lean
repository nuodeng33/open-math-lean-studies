module

public import StructureCompetition.Marks45.Ordered
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Analytic coordinate changes on the distinct position locus

NIL-SECANT-44-CHECK.md §1. The inverse uses the positive square root
of the discriminant. Its domain does not remove the locus π = 0.
-/

@[expose] public section
namespace StructureCompetition.Marks45
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

open scoped ContDiff

theorem discriminant_smooth (z : Chart) : ContDiffAt ℝ ω discriminant z := by
  unfold discriminant
  fun_prop

theorem ordered_smooth {z : Chart} (h : 0 < discriminant z) :
    ContDiffAt ℝ ω ordered z := by
  have hr := (discriminant_smooth z).sqrt h.ne'
  have hm : ContDiffAt ℝ ω minus z := by unfold minus;fun_prop
  have hp : ContDiffAt ℝ ω plus z := by unfold plus;fun_prop
  unfold ordered interpolate
  fun_prop

theorem forget_smooth {d : Ordered} (h : ascending d) :
    ContDiffAt ℝ ω forget d := by
  have hp : d.2.2.2.2-d.2.2.2.1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt h)
  have hr : ContDiffAt ℝ ω (fun e : Ordered => (e.2.2.2.2-e.2.2.2.1)⁻¹) d := by
    apply ContDiffAt.inv (by fun_prop)
    exact hp
  unfold forget readAffine
  dsimp only
  fun_prop

theorem strict_iff {z : Chart} :
    Strict z ↔ 0 < discriminant z ∧ armGuard z (minus z) ∧ armGuard z (plus z) ∧ pivot z.1 ≠ 0 := by
  constructor
  · intro h
    have he := h.distinct
    exact ⟨he,h.split _ ((position_roots he.le).mpr (Or.inr rfl)),
      h.split _ ((position_roots he.le).mpr (Or.inl rfl)),h.fourth⟩
  rintro ⟨hd,hm,hp,ht⟩
  refine ⟨hd,?_,ht⟩
  intro v hv
  rcases (position_roots hd.le).mp hv with rfl|rfl
  · exact hp
  exact hm

theorem ascending_open : IsOpen {d : Ordered | ascending d} :=
  isOpen_lt (f:=fun d : Ordered => d.2.2.2.1) (g:=fun d => d.2.2.2.2) (by fun_prop) (by fun_prop)

theorem distinct_open : IsOpen {z : Chart | 0 < discriminant z} :=
  isOpen_lt continuous_const (continuous_iff_continuousAt.mpr fun z =>
    (discriminant_smooth z).continuousAt)

end
end StructureCompetition.Marks45
