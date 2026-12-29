module

public import RankCompetition.NR01.GaleTenLPGrid
public import RankCompetition.NR01.GaleTenBudget99

/-!
# Remaining cuts of roster row 99
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 150000
namespace RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan99

private def exceptions0 : List Trial := [
  ⟨649, [79,91,94,124,143,158,182,188,199,205,217,227,230,236,241,248,355,358,369,372,395,409,419,433,539,566,595,598,666,690,779,793,806,820,835,838,849,852,906,920,930,944], 207055, [217340,623476,657291,598619,660150,459235,459249], []⟩
]

private theorem finish0 : Cleaned 99 parcel0 :=
  ⟨exceptions0,by decide +kernel⟩

private def exceptions1 : List Trial := [

]

private theorem finish1 : Cleaned 99 parcel1 :=
  ⟨exceptions1,by decide +kernel⟩

private def exceptions2 : List Trial := [

]

private theorem finish2 : Cleaned 99 parcel2 :=
  ⟨exceptions2,by decide +kernel⟩

theorem complete : Completed 99 :=
  ⟨parcels,prepared,
    (cleaned_cons finish0 (cleaned_cons finish1 (cleaned_cons finish2 (cleaned_nil 99))))⟩

end RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan99
