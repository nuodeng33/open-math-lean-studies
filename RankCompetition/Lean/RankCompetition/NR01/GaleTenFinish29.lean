module

public import RankCompetition.NR01.GaleTenLPGrid
public import RankCompetition.NR01.GaleTenBudget29

/-!
# Remaining cuts of roster row 29
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 150000
namespace RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan29

private def exceptions0 : List Trial := [

]

private theorem finish0 : Cleaned 29 parcel0 :=
  ⟨exceptions0,by decide +kernel⟩

private def exceptions1 : List Trial := [
  ⟨481, [124,143,155,158,179,182,188,205,217,236,241,248,271,283,333,339,345,346,391,422,451,453,482,484,542,563,566,595,602,604,625,628,675,707,737,738,782,806,842,844,866,868], 217340, [77147,102115,401807,72286,401869,21663], [111878]⟩
]

private theorem finish1 : Cleaned 29 parcel1 :=
  ⟨exceptions1,by decide +kernel⟩

theorem complete : Completed 29 :=
  ⟨parcels,prepared,
    (cleaned_cons finish0 (cleaned_cons finish1 (cleaned_nil 29)))⟩

end RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan29
