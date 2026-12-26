import RankCompetition.TR05.Mean
import RankCompetition.TR05.Lines
import RankCompetition.TR05.Tags

/-! A verifiable criterion. Only a single boundary derivative must be
checked, with no measure, inverse or regularity hypothesis on that point. -/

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
variable {p : Entry n} {a b : Fin r}

/-- The rank test for a fixed pair is the sole additional hypothesis.
The amplitudes of all other rows can initially coincide. -/
theorem infinite_of_test (hd : 3 ≤ d) (hn : ∀ j, 2 ≤ n j) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable n r) (hab : a ≠ b) {x : Space p r}
    (ht : x (time p a) = 0) (h : Test a b x) : InfiniteMean n r := by
  obtain ⟨y,hy,hl,hi⟩ := transversal_tagging ht (transverse_of_test ht h)
  exact infinite_of_one_witness hd hn hr hg hab hy hl hi

end Pair
end RankCompetition.TR05
