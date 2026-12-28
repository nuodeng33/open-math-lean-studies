module

public import StructureCompetition.SignedGluing.OppositePath

/-!
# Limits of the two signed readout paths

FIVE-JOINT.md §4. The target values at positions ±1 are recovered
in the full polynomial space, including all early entries.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

theorem assembly_line (P : Prefix) (u v : Coords) (t : ℝ) :
    assembly P (u+t • v) = assembly P u + C t*frame P v := by
  rw [assembly_eq,assembly_eq]
  simp only [frame,Prefix.operand,Prefix.rows,Prefix.low,readQuad,readRows,oldValue,
    Prod.fst_add,Prod.snd_add,Pi.add_apply,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,
    smul_eq_mul,map_mul,map_add]
  ring

def oppositeVector (t : ℝ) := upperData 0 0 + t • lowerData 0 0 1

theorem opposite_read {t : ℝ} (ht : t = -1 ∨ t = 1) :
    rowsVector (readSquare (examplePrefix 0) (oppositeVector t)) = oppositeSix t 0 := by
  funext i
  rcases ht with rfl|rfl <;> fin_cases i <;>
    norm_num [oppositeVector,upperData,lowerData,oppositeSix,readSquare,squareTest,
      sqRows,polar,diagonal,upperRows,lowerRows,Rows.combine,examplePrefix,Prefix.u,
      Prefix.v,Prefix.h,rowsVector,readQuad,readRows,quadVector]

theorem opposite_origin {t : ℝ} (ht : t = -1 ∨ t = 1) :
    oppositePoint t 0 = sampleAtPosition t oppositeParams := by
  have he : (oppositeData t).1 = (oppositeVector t).1 := by
    simp [oppositeData,oppositeVector,upperData,lowerData]
  have hw : (oppositeData t).2.2 = (oppositeVector t).2.2 := by
    simp [oppositeData,oppositeVector,upperData,lowerData]
  have hu : assembleSquare (examplePrefix 0) (oppositeData t) (oppositeSix t 0) =
      assembly (examplePrefix 0) (oppositeVector t) := by
    rw [← opposite_read ht,← square_assembly]
    simp only [assembleSquare,he,hw]
  simp only [oppositePoint,mul_zero,hu,oppositeVector,assembly_line]
  rfl

theorem opposite_cost {t : ℝ} {σ : Bool} (ht : t = -1 ∨ t = 1)
    (hs : 0 ≤ orient σ (-t)) :
    rhoFive σ (sampleAtPosition t oppositeParams) = 0 := by
  rw [← opposite_origin ht,rhoFive,← Metric.mem_closure_iff_infDist_zero (signed_nonempty _)]
  apply mem_closure_of_tendsto ((opposite_continuous t).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ))))
  exact (show ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s from self_mem_nhdsWithin).mono
    (fun _ h => opposite_signed hs h)

end
end StructureCompetition.SignedGluing
