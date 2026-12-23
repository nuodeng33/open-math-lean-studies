module

public import StructureCompetition.SemiGeometry.Images
public import StructureCompetition.StableCore.Sharpness

/-! The recursive auxiliary coordinates carry their ordinary real vector space structure. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open RealProjection
noncomputable section

scoped instance auxGroup : ∀ n : ℕ, NormedAddCommGroup (AuxSpace n)
  | 0 => inferInstanceAs (NormedAddCommGroup PUnit)
  | n + 1 =>
    letI := auxGroup n
    inferInstanceAs (NormedAddCommGroup (AuxSpace n × ℝ))

scoped instance auxSpace : ∀ n : ℕ, NormedSpace ℝ (AuxSpace n)
  | 0 => inferInstanceAs (NormedSpace ℝ PUnit)
  | n + 1 =>
    letI := auxSpace n
    inferInstanceAs (NormedSpace ℝ (AuxSpace n × ℝ))

scoped instance auxFinite : ∀ n : ℕ, FiniteDimensional ℝ (AuxSpace n)
  | 0 => inferInstanceAs (FiniteDimensional ℝ PUnit)
  | n + 1 =>
    letI := auxFinite n
    inferInstanceAs (FiniteDimensional ℝ (AuxSpace n × ℝ))

theorem auxCube_semi : ∀ n : ℕ, Semi (fun x => x ∈ AuxCube n)
  | 0 => Semi.const True
  | n + 1 =>
    ((auxCube_semi n).preimage PMap.fst).and
      (((IsPoly.const (-1)).le PMap.snd.scalar).and (PMap.snd.scalar.le (IsPoly.const 1)))

end
end StructureCompetition.Intrinsic
