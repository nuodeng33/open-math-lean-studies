module

public import RankCompetition.NR01.GaleTenLPGrid
public import RankCompetition.NR01.GaleTenBudget18

/-!
# Remaining cuts of roster row 18
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 150000
namespace RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan18

private def exceptions0 : List Trial := [
  ⟨73, [79,91,94,115,118,124,143,155,158,179,182,188,217,248,327,333,355,369,391,397,419,433,457,614,620,678,684,721,744,752,838,844,849,866,880,902,908,913,930,944,961,968], 476113, [43134,272783,299878,281011,549624,43198,272719,299942,21599,21663], [111498,111748]⟩
]

private theorem finish0 : Cleaned 18 parcel0 :=
  ⟨exceptions0,by decide +kernel⟩

private def exceptions1 : List Trial := [
  ⟨120, [79,91,94,115,118,124,143,158,188,230,236,248,327,333,355,369,391,397,419,433,454,460,482,496,539,563,566,601,651,662,666,675,678,689,692,728,841,849,905,913,968,976], 217340, [182966,287577,272719,280947,272783,287704,43134,150195], [140609]⟩,
  ⟨125, [79,94,124,143,155,158,179,182,188,230,236,248,327,333,355,369,391,397,419,433,454,460,482,496,539,563,566,587,598,602,611,614,625,628,665,728,841,849,905,913,968,976], 217340, [117366,287641,272783,281011,272719,287704,43198,84595], [136516]⟩
]

private theorem finish1 : Cleaned 18 parcel1 :=
  ⟨exceptions1,by decide +kernel⟩

private def exceptions2 : List Trial := [

]

private theorem finish2 : Cleaned 18 parcel2 :=
  ⟨exceptions2,by decide +kernel⟩

theorem complete : Completed 18 :=
  ⟨parcels,prepared,
    (cleaned_cons finish0 (cleaned_cons finish1 (cleaned_cons finish2 (cleaned_nil 18))))⟩

end RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan18
