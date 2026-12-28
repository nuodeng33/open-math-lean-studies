module

public import StructureCompetition.Marks45.NilChange

/-!
# Analyticity of the pure shape coordinate substitutions

NIL-PHYSICAL-44.md §3. Both the direct substitution and the inverse
are global. In particular the replacement is nonsingular at the
compensation example before removing the zero-discriminant set.
-/

@[expose] public section
namespace StructureCompetition.Marks45
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

open scoped ContDiff

theorem replace_smooth {v : Chart → Fin 4 → ℝ} (hv : ContDiff ℝ ω v) :
    ContDiff ℝ ω (fun z => replaceFour z (v z)) := by
  unfold replaceFour
  apply ContDiff.prodMk (by fun_prop)
  apply ContDiff.prodMk _ (by fun_prop)
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [setFour] <;> fun_prop

theorem fixed_table {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : TableEntries → Chart → E) (hf : ContDiff ℝ ω (fun x : TableEntries × Chart => f x.1 x.2))
    (s : TableEntries) : ContDiff ℝ ω (f s) :=
  hf.comp (show ContDiff ℝ ω (fun z : Chart => (s,z)) by fun_prop)

theorem enter_smooth : ContDiff ℝ ω enterNil :=
  replace_smooth (fixed_table shape shape_smooth 0)

theorem offsets_smooth : ContDiff ℝ ω removeOffsets := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [removeOffsets,offset4,offset3,offset2] <;> fun_prop

theorem leave_smooth : ContDiff ℝ ω leaveNil := replace_smooth offsets_smooth

end
end StructureCompetition.Marks45
