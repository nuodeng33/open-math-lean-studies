module

public import RankCompetition.NR01.GaleTenLPGrid
public import RankCompetition.NR01.GaleTenBudget57

/-!
# Remaining cuts of roster row 57
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 150000
namespace RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan57

private def exceptions0 : List Trial := [
  ⟨252, [118,124,143,155,158,179,182,188,199,205,227,230,236,271,283,307,327,333,355,369,370,409,457,465,542,598,604,625,632,689,696,721,737,744,782,794,838,844,850,920,968,976], 85363, [246513,283422,75983,43198,397773,283478,90585], [99786]⟩,
  ⟨827, [94,118,124,143,155,158,179,182,188,205,230,236,241,248,271,283,307,333,334,369,409,457,465,472,602,626,647,675,709,710,737,738,775,794,803,818,837,838,842,856,865,880], 217340, [346970,91609,69347,68943,542515,561894,537422,542577], [103872]⟩
]

private theorem finish0 : Cleaned 57 parcel0 :=
  ⟨exceptions0,by decide +kernel⟩

private def exceptions1 : List Trial := [
  ⟨435, [94,118,124,143,155,158,179,182,188,205,230,236,271,283,307,333,334,346,369,370,409,457,465,472,625,632,647,675,689,696,709,710,721,728,738,744,775,803,837,838,865,866], 91609, [246520,68943,803697,561894,21663,282974,43134,543411], [131915]⟩,
  ⟨676, [124,143,155,158,179,182,188,205,227,236,241,248,271,283,307,333,346,355,369,370,409,457,465,472,542,566,602,604,626,628,647,678,707,709,738,740,775,782,835,837,842,844], 217340, [85363,534287,91609,672438,534349,395675], [157062]⟩
]

private theorem finish1 : Cleaned 57 parcel1 :=
  ⟨exceptions1,by decide +kernel⟩

theorem complete : Completed 57 :=
  ⟨parcels,prepared,
    (cleaned_cons finish0 (cleaned_cons finish1 (cleaned_nil 57)))⟩

end RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan57
