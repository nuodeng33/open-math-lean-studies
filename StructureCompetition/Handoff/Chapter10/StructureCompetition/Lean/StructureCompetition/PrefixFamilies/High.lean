module

public import StructureCompetition.PrefixFamilies.Extension

/-! PREFIX-CONTACT §3. Greater than degree eighteen both inputs use the new direction. -/
@[expose] public section
namespace StructureCompetition.PrefixFamilies
open Polynomial PencilSelection
open scoped Polynomial
noncomputable section

variable {θ : Parameters} {U : Reg} {Y u v : ℝ[X]}

theorem first_bound (p : Program (space θ) 1 U) : bounded U 12 := extension_bound p

theorem same_degree (p : Program (space θ) 1 U) (hu : u ∈ U) (hv : v ∈ U)
    (du : 6 < u.natDegree) (dv : 6 < v.natDegree) : u.natDegree = v.natDegree := by
  have bound (f : ℝ[X]) (hf : f ∈ U) (df : 6 < f.natDegree) : bounded U f.natDegree := by
    rw [gate_generated p hf (above_bound (space_bound θ) df)]
    exact bounded_augment (bounded_mono (space_bound θ) df.le) le_rfl
  exact le_antisymm (bound v hv dv _ hu) (bound u hu du _ hv)

theorem high_inputs (p : Program (space θ) 1 U) (hu : u ∈ U) (hv : v ∈ U)
    (hr : Y-u*v ∈ U) (high : 18 < Y.natDegree) :
    9 < u.natDegree ∧ u.natDegree = v.natDegree ∧
    Y.natDegree = 2*u.natDegree ∧ (u*v).leadingCoeff = Y.leadingCoeff := by
  have low := first_bound p _ hr
  have small : (Y-u*v).natDegree < Y.natDegree := low.trans_lt (by omega)
  have deg := natDegree_sub_eq_left_of_natDegree_lt small
  rw [sub_sub_cancel] at deg
  have upper := natDegree_mul_le (p := u) (q := v)
  have ux := first_bound p _ hu
  have vx := first_bound p _ hv
  have same := same_degree p hu hv (by omega) (by omega)
  have du : 0 < u.natDegree := by omega
  have dv : 0 < v.natDegree := by omega
  have mul := natDegree_mul (show u ≠ 0 by intro eq;rw [eq,natDegree_zero] at du;omega)
    (show v ≠ 0 by intro eq;rw [eq,natDegree_zero] at dv;omega)
  refine ⟨by omega,same,by omega,?_⟩
  have top := coeff_eq_zero_of_natDegree_lt small
  rw [coeff_sub,sub_eq_zero] at top
  rw [leadingCoeff,leadingCoeff,deg,top]

theorem runs.high (h : runs θ 2 Y) (high : 18 < Y.natDegree) :
    Y.natDegree = 20 ∨ Y.natDegree = 22 ∨ Y.natDegree = 24 := by
  obtain ⟨_,p,_,hu,_,hv,r⟩ := runs_succ.mp h
  obtain ⟨_,_,eq,_⟩ := high_inputs p hu hv r high
  have := first_bound p _ hu
  omega

theorem forbidden {Θ : Set Parameters} (h : attainable Θ 2 Y) :
    Y.natDegree ≠ 21 ∧ Y.natDegree ≠ 23 := by
  obtain ⟨_,_,r⟩ := h
  by_cases high : 18 < Y.natDegree
  · have := r.high high
    omega
  omega

end
end StructureCompetition.PrefixFamilies
