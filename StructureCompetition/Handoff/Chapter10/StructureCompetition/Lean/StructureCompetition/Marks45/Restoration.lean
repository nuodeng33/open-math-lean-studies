module

public import StructureCompetition.Marks45.HeadRows
public import StructureCompetition.PencilSelection.PairTranslation

/-!
# Restoration of the two ordinary normalizations and the four low rows

NIL-PHYSICAL-44.md §1. In the full polynomial ring every early
readout, every nonzero output multiplier and every input translation
preserve realizability and exact degree forty-four.
-/

@[expose] public section
namespace StructureCompetition.Marks45
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

def restore (t U : ℝ[X]) (z : Chart) (e : ℝ[X]) (r b : ℝ) :=
  taylor b (C r*(output t U z+e))

variable {t U e : ℝ[X]} {A B D μ r : ℝ} {z : Chart}

theorem Inputs.standard (h : Inputs t U) (z : Chart) : StandardPair (F t U z) (G t U z) :=
  ⟨(h.upper z).monic,(h.upper z).degree,(h.lower z).monic,(h.lower z).degree⟩

theorem Inputs.old_head (h : Inputs t U) (z : Chart) (he : e ∈ early) :
    Head 44 (output t U z+e) :=
  (h.full z).add ((program_degree program_early _ he).trans (by decide))

theorem Inputs.restored (h : Inputs t U) (z : Chart) (he : e ∈ early)
    (hr : r ≠ 0) (b : ℝ) : (restore t U z e r b).natDegree = 44 := by
  rw [restore,natDegree_taylor,natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr hr)]
  exact (h.old_head z he).degree

theorem Table.restored (h : Table t U A B D μ) (hs : Strict z) (he : e ∈ early)
    (r b : ℝ) : ∃ R, Program initial 7 R ∧ restore t U z e r b ∈ R :=
  ⟨_,(h.seventh_program hs).translate b,
    Submodule.mem_map.mpr ⟨_,mul_C_mem r ((seventh t U z).add_mem
      (output_mem _ _ _) (early_le _ _ _ he)),rfl⟩⟩

theorem physical_restore (a b c τ : ℝ) (hs : Strict z) (he : e ∈ early)
    (hr : r ≠ 0) (u : ℝ) :
    let y := restore (X^4+C a*X^2+C b*X+C c) (C τ*X) z e r u
    y.natDegree = 44 ∧ ∃ R, Program initial 7 R ∧ y ∈ R :=
  ⟨(physical_inputs _ _ _ _).restored z he hr u,(table_rule _ _ _ _).restored hs he _ _⟩

end
end StructureCompetition.Marks45
