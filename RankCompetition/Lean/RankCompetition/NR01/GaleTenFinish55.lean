module

public import RankCompetition.NR01.GaleTenLPGrid
public import RankCompetition.NR01.GaleTenBudget55

/-!
# Remaining cuts of roster row 55
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 150000
namespace RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan55

private def exceptions0 : List Trial := [
  ⟨567, [94,115,118,124,143,155,158,179,182,188,199,227,241,248,271,283,327,334,339,346,364,397,428,488,614,665,678,709,710,721,728,738,793,837,849,856,868,901,905,932,968,992], 215283, [234214,537485,282974,410584,43134,75087,566248,410521], [164482,156290]⟩
]

private theorem finish0 : Cleaned 55 parcel0 :=
  ⟨exceptions0,by decide +kernel⟩

private def exceptions1 : List Trial := [
  ⟨456, [94,115,118,143,155,158,179,182,188,199,227,230,271,283,327,339,345,346,397,428,453,457,484,488,572,590,601,604,625,628,665,689,696,713,737,744,782,812,838,842,868,872], 77147, [340814,42681,38119,660156,213238,395719,918504,213721], [144256,131968]⟩
]

private theorem finish1 : Cleaned 55 parcel1 :=
  ⟨exceptions1,by decide +kernel⟩

theorem complete : Completed 55 :=
  ⟨parcels,prepared,
    (cleaned_cons finish0 (cleaned_cons finish1 (cleaned_nil 55)))⟩

end RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan55
