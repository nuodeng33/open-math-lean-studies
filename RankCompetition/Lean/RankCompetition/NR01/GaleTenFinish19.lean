module

public import RankCompetition.NR01.GaleTenLPGrid
public import RankCompetition.NR01.GaleTenBudget19

/-!
# Remaining cuts of roster row 19
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 150000
namespace RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan19

private def exceptions0 : List Trial := [
  ⟨388, [79,91,94,118,124,143,155,158,179,182,188,217,241,248,307,327,333,369,391,397,419,457,481,595,614,620,626,678,684,744,787,818,835,838,844,849,880,902,908,930,968,992], 346963, [43198,201165,299942,42233,43134,410097,21599,272719,304104,21663], [95373,95561]⟩,
  ⟨1031, [79,91,94,118,124,143,155,158,179,182,188,217,230,236,241,248,307,370,391,397,419,454,460,482,583,589,595,625,713,737,775,781,787,817,838,844,850,880,905,929,968,992], 217340, [535119,272783,660428,410035,672497,559986,21663,42233,660365,21599], [136005,107661]⟩
]

private theorem finish0 : Cleaned 19 parcel0 :=
  ⟨exceptions0,by decide +kernel⟩

private def exceptions1 : List Trial := [

]

private theorem finish1 : Cleaned 19 parcel1 :=
  ⟨exceptions1,by decide +kernel⟩

private def exceptions2 : List Trial := [

]

private theorem finish2 : Cleaned 19 parcel2 :=
  ⟨exceptions2,by decide +kernel⟩

theorem complete : Completed 19 :=
  ⟨parcels,prepared,
    (cleaned_cons finish0 (cleaned_cons finish1 (cleaned_cons finish2 (cleaned_nil 19))))⟩

end RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan19
