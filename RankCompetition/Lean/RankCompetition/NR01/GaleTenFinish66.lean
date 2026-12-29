module

public import RankCompetition.NR01.GaleTenLPGrid
public import RankCompetition.NR01.GaleTenBudget66

/-!
# Remaining cuts of roster row 66
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 150000
namespace RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan66

private def exceptions0 : List Trial := [
  ⟨966, [94,118,124,158,179,182,188,205,217,236,241,248,307,333,334,345,346,369,395,403,409,410,614,626,651,653,654,675,678,709,737,740,779,781,782,803,818,837,838,850,865,880], 217340, [363378,28059,7951,598733,282974], [160905]⟩
]

private theorem finish0 : Cleaned 66 parcel0 :=
  ⟨exceptions0,by decide +kernel⟩

private def exceptions1 : List Trial := [
  ⟨769, [124,143,158,179,182,188,205,217,227,236,241,248,271,307,333,345,346,355,369,370,395,403,409,410,542,566,602,604,626,628,647,678,707,709,738,740,775,782,835,837,842,844], 217340, [85363,28059,534287,672438,558819,534349], [156997]⟩
]

private theorem finish1 : Cleaned 66 parcel1 :=
  ⟨exceptions1,by decide +kernel⟩

theorem complete : Completed 66 :=
  ⟨parcels,prepared,
    (cleaned_cons finish0 (cleaned_cons finish1 (cleaned_nil 66)))⟩

end RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan66
