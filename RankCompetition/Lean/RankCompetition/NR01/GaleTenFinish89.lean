module

public import RankCompetition.NR01.GaleTenLPGrid
public import RankCompetition.NR01.GaleTenBudget89

/-!
# Remaining cuts of roster row 89
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 150000
namespace RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan89

private def exceptions0 : List Trial := [
  ⟨247, [79,118,124,143,155,179,182,188,199,205,217,227,230,236,241,248,331,334,345,348,355,369,398,412,539,563,598,626,662,666,779,793,803,817,838,852,866,880,902,906,916,920], 207055, [217340,591729,537486,561782,84211,537500,591715,213238], [103821,102851]⟩,
  ⟨791, [79,143,155,179,182,188,199,205,217,227,230,236,283,307,331,334,342,345,348,355,398,406,410,412,566,572,598,604,614,620,689,696,721,728,737,744,817,818,849,850,865,866], 207055, [31134,528179,660204,791382,84315,660156,528227,26974], [156939,157127]⟩
]

private theorem finish0 : Cleaned 89 parcel0 :=
  ⟨exceptions0,by decide +kernel⟩

private def exceptions1 : List Trial := [

]

private theorem finish1 : Cleaned 89 parcel1 :=
  ⟨exceptions1,by decide +kernel⟩

theorem complete : Completed 89 :=
  ⟨parcels,prepared,
    (cleaned_cons finish0 (cleaned_cons finish1 (cleaned_nil 89)))⟩

end RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan89
