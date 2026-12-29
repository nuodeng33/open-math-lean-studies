module

public import RankCompetition.NR01.GaleTenLPGrid
public import RankCompetition.NR01.GaleTenBudget86

/-!
# Remaining cuts of roster row 86
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 150000
namespace RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan86

private def exceptions0 : List Trial := [

]

private theorem finish0 : Cleaned 86 parcel0 :=
  ⟨exceptions0,by decide +kernel⟩

private def exceptions1 : List Trial := [

]

private theorem finish1 : Cleaned 86 parcel1 :=
  ⟨exceptions1,by decide +kernel⟩

theorem complete : Completed 86 :=
  ⟨parcels,prepared,
    (cleaned_cons finish0 (cleaned_cons finish1 (cleaned_nil 86)))⟩

end RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan86
