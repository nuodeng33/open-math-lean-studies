module

public import RankCompetition.NR01.GaleTenLPGrid
public import RankCompetition.NR01.GaleTenBudget85

/-!
# Remaining cuts of roster row 85
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 150000
namespace RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan85

private def exceptions0 : List Trial := [
  ⟨46, [79,91,94,124,143,155,158,179,182,188,199,205,227,230,236,307,310,339,342,345,409,433,457,611,614,628,632,696,737,744,803,806,820,835,838,852,856,920,929,944,961,968], 207055, [543542,304056,658147,272731,43198,213465,213244,537212,361441,21599], []⟩,
  ⟨393, [79,91,94,124,143,155,158,179,182,188,199,205,227,230,236,339,342,345,355,358,409,457,481,563,566,628,632,689,696,744,787,790,803,806,852,856,868,913,920,929,968,992], 207055, [312180,312241,272731,213244,591841,658099,43198,592726,213465,38119], []⟩,
  ⟨507, [79,91,94,124,143,155,158,179,182,188,199,205,227,230,236,248,307,310,355,358,409,433,457,481,595,598,601,628,728,752,787,790,793,820,835,838,841,868,920,944,968,992], 207055, [217340,559926,395747,535131,657353,395699,559974,566008], []⟩,
  ⟨681, [79,91,94,124,143,155,158,199,205,227,230,236,307,310,339,342,345,355,358,372,409,457,472,481,563,566,572,632,659,662,668,675,678,684,728,744,817,880,913,929,976,992], 207055, [117110,214489,535198,594668,591841,115059], []⟩
]

private theorem finish0 : Cleaned 85 parcel0 :=
  ⟨exceptions0,by decide +kernel⟩

private def exceptions1 : List Trial := [

]

private theorem finish1 : Cleaned 85 parcel1 :=
  ⟨exceptions1,by decide +kernel⟩

private def exceptions2 : List Trial := [
  ⟨593, [79,91,94,124,143,155,158,199,205,227,230,236,339,342,345,355,358,372,409,433,457,472,481,496,572,632,659,662,668,675,678,684,689,728,744,752,787,790,803,806,817,820], 207055, [189176,214489,51574,51891,180924,83441], [94917]⟩
]

private theorem finish2 : Cleaned 85 parcel2 :=
  ⟨exceptions2,by decide +kernel⟩

theorem complete : Completed 85 :=
  ⟨parcels,prepared,
    (cleaned_cons finish0 (cleaned_cons finish1 (cleaned_cons finish2 (cleaned_nil 85))))⟩

end RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan85
