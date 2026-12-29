module

public import RankCompetition.NR01.GaleTenLPGrid
public import RankCompetition.NR01.GaleTenBudget74

/-!
# Remaining cuts of roster row 74
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 150000
namespace RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan74

private def exceptions0 : List Trial := [
  ⟨43, [79,91,115,124,179,182,199,205,227,230,236,241,271,310,334,346,348,358,370,372,391,395,397,406,539,572,601,632,651,659,684,692,713,721,744,752,794,796,906,908,914,916], 215283, [145807,88438,594556,531350,594668,592475], [82114]⟩
]

private theorem finish0 : Cleaned 74 parcel0 :=
  ⟨exceptions0,by decide +kernel⟩

private def exceptions1 : List Trial := [
  ⟨274, [91,115,155,179,182,188,199,217,227,230,241,248,271,310,346,358,370,372,391,395,397,406,410,412,527,572,583,587,628,632,653,684,709,713,740,744,782,796,838,842,852,856], 215283, [145807,88438,672444,672504,658119,543578], [74763]⟩
]

private theorem finish1 : Cleaned 74 parcel1 :=
  ⟨exceptions1,by decide +kernel⟩

theorem complete : Completed 74 :=
  ⟨parcels,prepared,
    (cleaned_cons finish0 (cleaned_cons finish1 (cleaned_nil 74)))⟩

end RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan74
