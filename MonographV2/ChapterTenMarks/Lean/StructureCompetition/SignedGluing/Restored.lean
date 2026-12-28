module

public import StructureCompetition.SignedGluing.TestPoint

/-!
# Exact readouts at the two endpoints of transport

SIGNED-GLUING.md §2. The normalized approximant is recovered at
one endpoint. The other endpoint uses the target octic with its
original early shift, and a product at the common prefix.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

variable {P : Prefix} {x : TrialSpace} {v : Coords} {σ : Bool}

theorem vary_zero (P : Prefix) : vary P 0 = P := by simp [vary]

theorem vary_octic (P : Prefix) (t : ℝ) : (vary P t).H = P.H+C t*X^3 := by
  simp only [vary,Prefix.H,map_add]
  ring

theorem Active.restored (h : Active x v) :
    restorePoint (x,0,v,rowsVector (readSquare (base x) v)) = normalized x := by
  simp only [restorePoint,vary_zero,square_assembly,← show trialTop x = _ from h,
    normalized,shiftedLow,map_zero,zero_mul,add_zero]

theorem TestPoint.restored (h : TestPoint P x) (t : ℝ) (v : Coords) (q : Quad) :
    overPrefix (vary P t)
      (restorePoint (x,t,v,rowsVector (sqRows (vary P t) q))) := by
  simp only [restorePoint,h.recover]
  refine ⟨_,_,assemble_mark _ _ _,?_,rfl⟩
  rw [shiftedLow,vary_octic,add_sub_add_right_eq_sub]
  exact h.octic

theorem TestPoint.shifted (h : TestPoint P x) (σ : Bool) (e : ℝ)
    (v : Coords) (q : Quad) :
    overPrefix (chosen P σ e)
      (restorePoint (x,shift P σ e,v,rowsVector (sqRows (chosen P σ e) q))) :=
  h.restored _ _ _

end
end StructureCompetition.SignedGluing
