module

public import StructureCompetition.Symmetric.RawSquareComponents
public import StructureCompetition.Symmetric.RawSpare

@[expose] public section
open scoped Matrix Matrix.Norms.Elementwise Topology
open Filter
namespace StructureCompetition.RankOneAtom
open HermMat
variable {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}




/-- SYMMETRIC §1, unrestricted raw input, including every overcomplete
budget. The component containing a padded square component suffices. -/
theorem raw_exists_full_output (hn : 1 ≤ n) (hm : n ≤ m) :
    ∃ c, rawOutputs 𝕜 n m c = Set.univ :=
  raw_full_component_monotone hm (raw_square_exists_full_output hn)

theorem raw_all_menus (hn : 1 ≤ n) (hm : n ≤ m) (N : RealNorm (HermMat 𝕜 n)) :
    WithNorm.W_inf_norm N (rawOutputs 𝕜 n m) = 0 ∧
      ∀ j ≥ 1, WithNorm.W_norm N (rawOutputs 𝕜 n m) j = 0 :=
  raw_errors_of_full_output N (raw_exists_full_output hn hm)

/-- The loss from forgetting a zero-weight column occurs already in
the raw/effective comparison, independently of the proper example. -/
theorem raw_effective_square_gap (hn : 2 ≤ n) (N : RealNorm (HermMat 𝕜 n)) :
    WithNorm.W_norm N (rawOutputs 𝕜 n n) 1 = 0 ∧
      WithNorm.W_inf_norm N (outputs 𝕜 n n) = 0 ∧
      0 < WithNorm.W_norm N (outputs 𝕜 n n) 1 :=
  ⟨(raw_all_menus (by omega : 1 ≤ n) le_rfl N).2 1 le_rfl,component_every_norm_gap hn N⟩

end StructureCompetition.RankOneAtom
