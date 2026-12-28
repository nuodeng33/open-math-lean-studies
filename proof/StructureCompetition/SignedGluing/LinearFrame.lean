module

public import StructureCompetition.SignedGluing.SignedScalar

/-!
# One linear left inverse at a nondegenerate frame

SIGNED-GLUING.md §3. Choose a left inverse at the limiting prefix.
The compressed square matrix can then be inverted near that prefix.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

theorem frame_add (P : Prefix) (v w : Coords) :
    frameMap P (v+w) = frameMap P v + frameMap P w := by
  rw [frameMap,frameMap,frameMap,← map_add]
  congr 1
  simp only [frame,Prefix.operand,Prefix.rows,Prefix.low,readQuad,readRows,oldValue,
    Prod.fst_add,Prod.snd_add,Pi.add_apply,map_add]
  ring

def linearFrame (P : Prefix) : Coords →L[ℝ] Ambient :=
  LinearMap.toContinuousLinearMap {
    toFun := frameMap P
    map_add' := frame_add P
    map_smul' := frame_smul P }

abbrev Retract := Ambient →L[ℝ] Coords
abbrev EndFrame := Coords →L[ℝ] Coords

def compression (L : Retract) (P : Prefix) : EndFrame := L.comp (linearFrame P)

def decodeFrame (L : Retract) (P : Prefix) (z : Ambient) :=
  Ring.inverse (compression L P) (L z)

variable {P : Prefix} {L : Retract}

theorem retract_exists (hh : P.h ≠ 0) : ∃ L, compression L P = 1 := by
  have hi : Function.Injective (linearFrame P).toLinearMap := frame_map_injective hh
  obtain ⟨l,hl⟩ := (linearFrame P).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨LinearMap.toContinuousLinearMap l,?_⟩
  apply ContinuousLinearMap.ext
  intro v
  exact LinearMap.congr_fun hl v

theorem decode_frame (h : IsUnit (compression L P)) (v : Coords) :
    decodeFrame L P (frameMap P v) = v :=
  DFunLike.congr_fun (Ring.inverse_mul_cancel _ h) v

end
end StructureCompetition.SignedGluing
