import RankCompetition.TR05.Presentation
import RankCompetition.TR05.FourAll
import RankCompetition.TR05.FanAspect

/-!
Two applications with no divergence hypothesis. The stable component
is chosen on the actual space of ordered rank-one summands.
-/

set_option autoImplicit false
noncomputable section

open NLA.Statements.TR06
namespace RankCompetition.TR05

variable {d r l : ℕ} {n : Fin d → ℕ}

theorem four_persistent (hd : 3 ≤ d) (hn : ∀ i, 2 ≤ n i) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable n r) (hu : ∀ i, n i ≤ 4) :
    Persistent n r :=
  persists_of_infinite (four_all hd hn hr hg hu).1

theorem one_free_persistent (hn : ∀ j, 2 ≤ n j) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable n r) (i : Fin d)
    (hd : 268+27*l ≤ d) (hb : ∀ j, j ≠ i → n j ≤ 2^l+1) :
    Persistent n r :=
  persists_of_infinite (one_free hn hr hg i hd hb).1

end RankCompetition.TR05
