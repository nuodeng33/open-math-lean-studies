import KSFullSplit
import KSFinalThirtyTwo

namespace KSFull
open Finset
open scoped Matrix
noncomputable section
local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)

def family {d : ℚ} (hd : d ≠ 0) : KSFinal.Family ℚ (Fin 8) QMat where
  E := eV d
  ν := nuV d
  nz := nuV_ne hd
  sq := eV_square d
  anti := eV_anti d

theorem fourCentral {d : ℚ} (hd : d ≠ 0) :
    Module.finrank ℚ (family hd).Z = 4 :=
  KSFinal.Family.rank_eight _

def zBasis {d : ℚ} (hd : d ≠ 0) : Module.Basis (Fin 4) ℚ (family hd).Z :=
  (Module.finBasis ℚ (family hd).Z).reindex (finCongr (fourCentral hd))

def onPlane {d : ℚ} (hd : d ≠ 0) : (Finset (Fin 8) → (family hd).Z) ≃ₗ[ℚ] QMat :=
  (family hd).centralExpansion (by decide)

theorem splitFull {d : ℚ} (hd : d ≠ 0) :
    (∀ A : QMat, omitPos d (omitPos d A) = omitPos d A) ∧
    (∀ A : QMat, A ∈ LinearMap.range (omitPos d) ↔
       ∃ v : Fin 8 → ℚ, A = ∑ i, v i • (family hd).E i) ∧
    Module.finrank ℚ (family hd).Z = 4 ∧
    (∃ w : Fin 4 → (family hd).Z, ∀ x : QMat,
      (∑ s : Finset (Fin 8), ∑ j : Fin 4,
          Matrix.trace ((((family hd).word s)⁻¹).val * (x * (w j).val)) •
        (((family hd).word s).val * (zBasis hd j).val)) = x) := by
  refine ⟨eightProjection hd,eightRange hd,fourCentral hd,?_⟩
  exact KSFinal.Family.matrix_recovery (by decide) (family hd) (zBasis hd)

theorem fullCoordinates {d : ℚ} (hd : d ≠ 0) :
    (∀ A, omitPos d A = ∑ i, (pairing ((family hd).E i) A / (family hd).ν i) • (family hd).E i) ∧
    (∃ (b : Module.Basis (Fin 4) ℚ (family hd).Z) (w : Fin 4 → (family hd).Z),
      ∀ x : QMat, (∑ s : Finset (Fin 8), ∑ j : Fin 4,
        ((((-1 : ℚ)^(s.card*(s.card-1)/2) * ∏ i ∈ s, (family hd).ν i)⁻¹) *
          Matrix.trace (((family hd).word s).val * (x * (w j).val))) •
          (((family hd).word s).val * (b j).val)) = x) :=
  ⟨eightSplit hd,KSFinal.Family.thirty_two (family hd)⟩

end
end KSFull
