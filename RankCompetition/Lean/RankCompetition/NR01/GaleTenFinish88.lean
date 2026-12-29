module

public import RankCompetition.NR01.GaleTenLPGrid
public import RankCompetition.NR01.GaleTenBudget88

/-!
# Remaining cuts of roster row 88
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 150000
namespace RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan88

private def exceptions0 : List Trial := [
  ⟨125, [79,94,124,143,179,182,199,205,227,230,236,241,307,310,331,342,345,346,355,358,369,372,395,403,542,572,601,632,654,662,684,692,713,721,744,752,793,794,905,906,913,914], 207055, [117110,528275,594556,559798,852825,426419], [164417]⟩,
  ⟨218, [79,94,124,143,158,179,182,188,199,205,217,227,230,236,241,248,331,345,355,358,369,372,395,409,563,566,598,602,659,666,803,806,817,820,838,842,852,856,899,906,913,920], 207055, [217340,688819,623476,534411,623462,84211,534425,43198], []⟩
]

private theorem finish0 : Cleaned 88 parcel0 :=
  ⟨exceptions0,by decide +kernel⟩

private def exceptions1 : List Trial := [

]

private theorem finish1 : Cleaned 88 parcel1 :=
  ⟨exceptions1,by decide +kernel⟩

private def exceptions2 : List Trial := [
  ⟨622, [79,143,158,179,182,188,199,205,227,230,236,241,307,310,331,342,355,358,369,372,395,403,409,410,542,572,590,598,620,628,665,696,713,721,744,752,793,794,841,842,849,850], 207055, [117110,28059,558833,660156,528203], [120073]⟩,
  ⟨683, [143,158,179,182,188,199,205,217,227,230,236,241,307,310,331,345,355,358,369,372,395,403,409,410,527,542,572,583,587,589,620,628,696,728,744,752,790,794,838,842,852,856], 28059, [123640,80463,820084,43198,38119,426419], [145111]⟩,
  ⟨691, [143,158,179,182,188,205,217,227,230,236,241,248,307,310,331,345,355,358,369,372,395,403,409,410,527,542,572,587,589,620,628,632,647,707,709,710,790,794,838,842,852,856], 28059, [94844,73415,43198,42233,84211,84826], [137175]⟩
]

private theorem finish2 : Cleaned 88 parcel2 :=
  ⟨exceptions2,by decide +kernel⟩

theorem complete : Completed 88 :=
  ⟨parcels,prepared,
    (cleaned_cons finish0 (cleaned_cons finish1 (cleaned_cons finish2 (cleaned_nil 88))))⟩

end RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan88
