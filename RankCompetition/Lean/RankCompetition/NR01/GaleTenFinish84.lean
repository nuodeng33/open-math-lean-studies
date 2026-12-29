module

public import RankCompetition.NR01.GaleTenLPGrid
public import RankCompetition.NR01.GaleTenBudget84

/-!
# Remaining cuts of roster row 84
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 150000
namespace RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan84

private def exceptions0 : List Trial := [
  ⟨703, [79,91,94,124,143,158,182,188,199,241,283,310,339,342,369,372,395,409,410,433,434,451,481,589,601,620,632,653,665,678,684,696,709,710,721,752,806,838,868,930,962,992], 150939, [475633,545404,398278,43198,21599,558833,397750,545468,336219,100726], [87235]⟩
]

private theorem finish0 : Cleaned 84 parcel0 :=
  ⟨exceptions0,by decide +kernel⟩

private def exceptions1 : List Trial := [
  ⟨210, [79,91,94,124,143,158,188,199,205,230,236,248,283,339,342,358,369,372,395,410,451,481,482,601,625,662,678,692,713,728,737,752,790,793,806,817,820,905,914,920,929,930], 207055, [217340,852849,398230,36323,336219,566008,397798,149233,51574,852961], [66181]⟩,
  ⟨1154, [79,91,94,124,158,182,188,199,230,236,283,310,339,342,358,369,372,410,433,434,451,481,482,527,589,601,625,632,647,654,689,696,709,716,737,744,779,793,899,906,913,920], 117110, [141005,141209,43198,213489,36323,213244,592583,21599,543642,543515,42617], [103624]⟩
]

private theorem finish1 : Cleaned 84 parcel1 :=
  ⟨exceptions1,by decide +kernel⟩

private def exceptions2 : List Trial := [

]

private theorem finish2 : Cleaned 84 parcel2 :=
  ⟨exceptions2,by decide +kernel⟩

theorem complete : Completed 84 :=
  ⟨parcels,prepared,
    (cleaned_cons finish0 (cleaned_cons finish1 (cleaned_cons finish2 (cleaned_nil 84))))⟩

end RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan84
