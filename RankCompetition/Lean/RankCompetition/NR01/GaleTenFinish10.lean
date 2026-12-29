module

public import RankCompetition.NR01.GaleTenLPGrid
public import RankCompetition.NR01.GaleTenBudget10

/-!
# Remaining cuts of roster row 10
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 150000
namespace RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan10

private def exceptions0 : List Trial := [
  ⟨216, [79,91,94,115,118,124,143,155,158,179,182,188,248,327,333,345,358,391,397,409,422,460,472,611,620,625,675,684,689,716,744,752,835,849,866,868,899,913,930,932,964,976], 234220, [21599,296867,21663,296803,198093,198385,43134,43198,531302,531366], [108038,112064]⟩
]

private theorem finish0 : Cleaned 10 parcel0 :=
  ⟨exceptions0,by decide +kernel⟩

private def exceptions1 : List Trial := [
  ⟨30, [79,91,94,115,118,124,155,158,179,182,188,236,248,327,333,345,358,397,409,422,460,472,482,484,527,611,625,651,653,654,675,689,738,752,775,835,849,901,902,913,962,976], 217340, [138895,203238,543347,594759,198371,21599,43134], [132619]⟩,
  ⟨47, [91,94,115,118,124,143,155,158,179,182,188,236,248,333,345,358,391,397,409,422,460,472,482,484,527,587,589,590,611,625,675,689,738,752,775,837,838,849,899,913,962,976], 217340, [73295,203238,543411,660359,198371,43134,21663], [132619]⟩
]

private theorem finish1 : Cleaned 10 parcel1 :=
  ⟨exceptions1,by decide +kernel⟩

theorem complete : Completed 10 :=
  ⟨parcels,prepared,
    (cleaned_cons finish0 (cleaned_cons finish1 (cleaned_nil 10)))⟩

end RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan10
