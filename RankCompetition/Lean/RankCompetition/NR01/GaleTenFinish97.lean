module

public import RankCompetition.NR01.GaleTenLPGrid
public import RankCompetition.NR01.GaleTenBudget97

/-!
# Remaining cuts of roster row 97
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 150000
namespace RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan97

private def exceptions0 : List Trial := [
  ⟨858, [79,143,155,158,179,182,188,199,205,217,230,236,248,283,307,310,331,345,346,358,419,451,482,542,572,590,602,620,632,689,721,752,790,817,820,838,849,850,868,929,961,992], 207055, [85339,559926,100081,397798,43198,795482,99811,86870,410035,559974], [66505]⟩
]

private theorem finish0 : Cleaned 97 parcel0 :=
  ⟨exceptions0,by decide +kernel⟩

private def exceptions1 : List Trial := [
  ⟨392, [79,94,124,143,155,158,179,182,188,199,205,230,236,248,283,307,310,331,346,358,419,451,481,482,598,628,665,689,713,728,737,752,790,793,817,820,838,841,850,856,865,868], 207055, [349014,101859,217340,83697], [103745]⟩
]

private theorem finish1 : Cleaned 97 parcel1 :=
  ⟨exceptions1,by decide +kernel⟩

private def exceptions2 : List Trial := [
  ⟨816, [79,94,124,143,158,188,199,205,217,230,236,248,331,342,345,346,358,369,372,419,451,481,482,625,651,662,665,666,675,678,692,721,737,752,779,790,793,794,803,806,817,820], 207055, [182001,101859,217340,274782,20123,51574,19803,51894], []⟩
]

private theorem finish2 : Cleaned 97 parcel2 :=
  ⟨exceptions2,by decide +kernel⟩

theorem complete : Completed 97 :=
  ⟨parcels,prepared,
    (cleaned_cons finish0 (cleaned_cons finish1 (cleaned_cons finish2 (cleaned_nil 97))))⟩

end RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan97
