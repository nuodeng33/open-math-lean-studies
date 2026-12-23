module

public import StructureCompetition.BinaryForms.SymmetricDifference

/-! Transport the paired differences to real projections and annihilate any prescribed ridge direction exactly. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {S : Finset ℝ} {b t ε : ℝ}

def shiftList (ε : ℝ) (J : List ℝ) := J.map (fun u => ε • cis (u+π/2))

theorem shift_length (ε : ℝ) (J : List ℝ) : (shiftList ε J).length=J.length := by
  rw [shiftList,List.length_map]

theorem shift_norm (hε : 0<ε) (J : List ℝ) :
    ∀ v∈shiftList ε J, ‖v‖≤ε := by
  intro v hv
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hv
  rw [norm_smul,circle_norm,mul_one,Real.norm_eq_abs,abs_of_pos hε]

theorem paired_projection (V : List ℂ) (t : ℝ) (f : ℝ → ℝ) (z : ℂ) :
    paired V (fun w => f (coordAt t w)) z=paired (V.map (coordAt t)) f (coordAt t z) := by
  induction V generalizing z with
  | nil => rfl
  | cons v V ih =>
    simp only [List.map_cons,paired,centered,ih,coordAt_add,coordAt_sub]

theorem paired_zero {V : List ℝ} (hv : 0∈V) (f : ℝ → ℝ) (x : ℝ) : paired V f x=0 := by
  induction V generalizing x with
  | nil => exact (List.not_mem_nil hv).elim
  | cons v V ih =>
    rcases List.mem_cons.mp hv with rfl|hv
    · simp [paired,centered]
    simp only [paired,centered,ih hv,sub_self,zero_div]

theorem shifted_projection (ε t s : ℝ) :
    coordAt t (ε • cis (s+π/2))=ε*sin (t-s) := by
  rw [coordAt_scale,coordAt_cis,show s+π/2-t=π/2-(t-s) by ring,Real.cos_pi_div_two_sub]

theorem paired_kill (d : ℕ) (ε : ℝ) {J : List ℝ} (ht : chart b t∈J) (z : ℂ) :
    paired (shiftList ε J) (fun w => coordAt t w^d) z=0 := by
  rw [paired_projection (f := fun y => y^d)]
  apply paired_zero
  apply List.mem_map.mpr
  refine ⟨_,List.mem_map.mpr ⟨chart b t,ht,rfl⟩,?_⟩
  rw [shifted_projection,←abs_eq_zero,abs_mul,sine_chart,sub_self,sin_zero,abs_zero,mul_zero]

theorem plane_mixture (d : ℕ) (S : Finset ℝ) (w : ℝ → ℝ) :
    planeForm d (mixture d S w)=fun z => ∑ s∈S, w s*coordAt s z^d := by
  funext z
  rw [planeForm,←pair_atom,mixture_pair]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [traceForm,hom_atom,coordAt_formula]
  ring

end
end StructureCompetition.BinaryForms
