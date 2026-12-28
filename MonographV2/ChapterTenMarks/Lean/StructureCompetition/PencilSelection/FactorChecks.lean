module

public import StructureCompetition.PencilSelection.UniformRows

/-!
# All four pair guards in the monomial box

PAIR-OBSTRUCTION.md §§1–4. Each inequality follows by integer
interval arithmetic on the entire parameter box, using exactly
the polynomial pair returned before restoring the dilation.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def checkedChi (z : InBox) :=
  let P := checkedPrefix z
  2*(2*P.h3+P.h-P.h6*P.h5)/9

theorem checkedChi_val (z : InBox) : (checkedChi z).val = chi (seedF z.val) (seedG z.val) := by
  have h := seed_recipe z.property
  exact (weak_chi h.standard h.square.1 h.square.2).symm

def factorTests (z : InBox) :=
  (commonLaurent z 6).nonzero && (commonLaurent z 7).nonzero &&
    (checkedChi z).nonzero && (commonMinor z).nonzero

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
theorem factor_checked (z : InBox) : factorTests z = true := by
  change factorTests midSeed = true
  decide +kernel

theorem seed_guards (z : InBox) : PairGuards (seedF z.val) (seedG z.val) := by
  have h := factor_checked z
  simp only [factorTests,Bool.and_eq_true] at h
  constructor
  · rw [← commonLaurent_val]
    exact CheckedScalar.ne h.1.1.1
  · rw [← commonLaurent_val]
    exact CheckedScalar.ne h.1.1.2
  · rw [← checkedChi_val]
    exact CheckedScalar.ne h.1.2
  rw [← commonMinor_val]
  exact CheckedScalar.ne h.2

end
end StructureCompetition.PencilSelection
