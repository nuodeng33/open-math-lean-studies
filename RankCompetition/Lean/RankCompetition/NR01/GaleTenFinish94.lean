module

public import RankCompetition.NR01.GaleTenLPGrid
public import RankCompetition.NR01.GaleTenBudget94

/-!
# Remaining cuts of roster row 94
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 150000
namespace RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan94

private def exceptions0 : List Trial := [
  ⟨596, [79,124,143,155,158,179,182,188,199,205,227,230,236,283,286,307,331,334,345,348,355,433,465,481,566,601,614,628,632,665,696,713,721,744,790,818,838,852,866,944,976,992], 207055, [221913,299830,395747,43198,537212,395699,299878,21663], [99721]⟩
]

private theorem finish0 : Cleaned 94 parcel0 :=
  ⟨exceptions0,by decide +kernel⟩

private def exceptions1 : List Trial := [
  ⟨879, [124,143,155,158,179,182,188,205,217,227,236,248,283,286,307,331,334,345,348,355,433,465,481,496,527,566,587,589,590,628,647,678,707,709,738,740,790,818,838,852,866,880], 217340, [73295,116209,299830,558819,21663], [107973]⟩
]

private theorem finish1 : Cleaned 94 parcel1 :=
  ⟨exceptions1,by decide +kernel⟩

private def exceptions2 : List Trial := [
  ⟨357, [79,143,155,158,179,182,188,199,205,227,230,236,283,286,307,331,334,342,355,370,433,465,481,496,566,572,598,614,620,626,665,696,713,721,744,752,793,796,841,844,849,852], 207055, [116209,119414,660156,90462,660204,43198], [144577]⟩
]

private theorem finish2 : Cleaned 94 parcel2 :=
  ⟨exceptions2,by decide +kernel⟩

theorem complete : Completed 94 :=
  ⟨parcels,prepared,
    (cleaned_cons finish0 (cleaned_cons finish1 (cleaned_cons finish2 (cleaned_nil 94))))⟩

end RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan94
