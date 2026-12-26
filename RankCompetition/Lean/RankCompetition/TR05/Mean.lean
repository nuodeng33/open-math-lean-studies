import RankCompetition.TR05.Chart
import NLA.Proofs.TR06.Final

/-! Finite angular mean and infinite ordinary mean are tested for exactly
the same identifiable output law. Only the numerator changes. -/

set_option autoImplicit false
noncomputable section

open NLA.Statements.TR06
open Set MeasureTheory
open scoped ENNReal
namespace RankCompetition.TR05

variable {d r : ℕ} {n : Fin d → ℕ}

open Filter NLA.TR06.Segre
open scoped Topology

namespace Pair
open NLA.Proofs.TR06

/-- The public angular result is stated for r≥3. Its annular lemmas
already give the same conclusion, and hence a true normalizer, at r=2. -/
theorem angular (hd : 3 ≤ d) (hn : ∀ j, 2 ≤ n j) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable n r) : FiniteAngularMean n r := by
  by_cases h : 3 ≤ r
  · exact target d n r hd hn h hg
  have hd0 : 0 < d := by omega
  have hn0 : ∀ j, 0 < n j := fun j => Nat.lt_of_lt_of_le (by decide) (hn j)
  have he := Model.generic_iff.mp hg
  have ha := AlgebraicLocus.generic_smoothRegular_full_measure hd0 hn0 hr he
  have hp := AlgebraicLocus.generic_smooth_annular_volume_pos hd0 hn0 hr he
  have hf := normalizedAnnularGraph_volume_lt_top (n:=n) (r:=r) hd0
  obtain ⟨hv,hw⟩ := NormalizedGraphArea.actualAnnularBounds_of_graphVolume_lt_top hd0 hf
  exact Model.finiteAngularMean_of_actualAnnularBounds hd0 (by omega) ha hp hv hw

theorem infinite_of_one_witness (hd : 3 ≤ d) (hn : ∀ j, 2 ≤ n j) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable n r)
    {p : Entry n} {a b : Fin r} (hab : a ≠ b) {x : Space p r}
    (ht : x (time p a) = 0) (hl : Tagged a b x) (hA : Transverse a b x) :
    InfiniteMean n r := by
  have hz := angular hd hn hr hg
  exact infiniteMean_of_integral hz.1 hz.2.1
    (integral_top (by omega) (fun j => Nat.lt_of_lt_of_le (by decide) (hn j))
      hr hg hab ht hl hA)

end Pair
end RankCompetition.TR05
