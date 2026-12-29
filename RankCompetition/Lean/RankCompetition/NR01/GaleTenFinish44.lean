module

public import RankCompetition.NR01.GaleTenLPGrid
public import RankCompetition.NR01.GaleTenBudget44

/-!
# Remaining cuts of roster row 44
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 150000
namespace RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan44

private def exceptions0 : List Trial := [
  ⟨135, [79,91,94,115,124,155,158,179,182,188,205,217,241,271,310,327,342,370,372,395,397,398,422,453,611,620,632,675,684,696,716,728,737,752,835,866,868,899,930,932,961,964], 104822, [238328,138639,296803,230372,198875], [128399]⟩,
  ⟨1249, [79,91,94,115,124,155,158,179,182,188,236,248,271,310,327,342,370,372,395,397,398,422,482,484,589,601,611,625,653,665,675,689,716,728,738,752,835,837,899,901,962,964], 217340, [138639,104822,543347,531271,543411,43198,410038], []⟩
]

private theorem finish0 : Cleaned 44 parcel0 :=
  ⟨exceptions0,by decide +kernel⟩

private def exceptions1 : List Trial := [

]

private theorem finish1 : Cleaned 44 parcel1 :=
  ⟨exceptions1,by decide +kernel⟩

private def exceptions2 : List Trial := [

]

private theorem finish2 : Cleaned 44 parcel2 :=
  ⟨exceptions2,by decide +kernel⟩

theorem complete : Completed 44 :=
  ⟨parcels,prepared,
    (cleaned_cons finish0 (cleaned_cons finish1 (cleaned_cons finish2 (cleaned_nil 44))))⟩

end RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan44
