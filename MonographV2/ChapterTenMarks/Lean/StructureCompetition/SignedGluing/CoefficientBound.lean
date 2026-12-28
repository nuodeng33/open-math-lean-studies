module

public import StructureCompetition.SignedGluing.UniformInverse

/-!
# Uniform bounds for quotient, old and visible square coordinates

FIVE-JOINT.md §2. The norm bound is on the coordinates extracted
from the readout. It does not constrain a difference of the two
actual operands producing the square.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

variable {A : Set TrialSpace} {x : TrialSpace} {v : Coords}

def Active (x : TrialSpace) (v : Coords) := trialTop x = assembly (base x) v

theorem Active.map (h : Active x v) : frameMap (base x) v = remainder x := by
  rw [remainder,show trialTop x = _ from h,assembly_eq,map_add,add_sub_cancel_left]
  rfl

theorem active_bound (hA : IsCompact A) (hw : ∀ x ∈ A, window x) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ x ∈ A, ∀ v, Active x v → ‖v‖ ≤ K := by
  obtain ⟨L,hL,he⟩ := frame_control hA hw
  have hs : ContinuousOn remainder A :=
    fun _ hx => (hw _ hx).remainder_smooth.continuousAt.continuousWithinAt
  obtain ⟨M,hM⟩ := hA.exists_bound_of_continuousOn hs
  refine ⟨max 1 (L*M),le_max_left ..,fun x hx v hv => ?_⟩
  apply (he x hx v).trans
  rw [hv.map]
  exact (mul_le_mul_of_nonneg_left (hM x hx) (zero_le_one.trans hL)).trans (le_max_right ..)

theorem visible_bound (hA : IsCompact A) (hw : ∀ x ∈ A, window x) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ x ∈ A, ∀ v, Active x v →
      ‖v‖ ≤ K ∧ ‖rowsVector (readSquare (base x) v)‖ ≤ K := by
  obtain ⟨B,hB,hb⟩ := active_bound hA hw
  let f (z : TrialSpace × Coords) := rowsVector (readSquare (base z.1) z.2)
  have hs : ContinuousOn f (A ×ˢ Metric.closedBall (0:Coords) B) := by
    intro z hz
    have hi : ContDiffAt ℝ 1 (fun p : TrialSpace × Coords => p) z := contDiffAt_id
    exact (((hw _ hz.1).smooth.comp hi.fst).test hi.snd).continuousAt.continuousWithinAt
  obtain ⟨M,hM⟩ := (hA.prod (isCompact_closedBall (0:Coords) B)).exists_bound_of_continuousOn hs
  refine ⟨max B M,hB.trans (le_max_left ..),fun x hx v hv => ?_⟩
  have h₁ := hb x hx v hv
  exact ⟨h₁.trans (le_max_left ..),(hM (x,v) ⟨hx,by simpa [Metric.mem_closedBall] using h₁⟩
    ).trans (le_max_right ..)⟩

end
end StructureCompetition.SignedGluing
