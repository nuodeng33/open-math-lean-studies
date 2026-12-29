module

public import RankCompetition.NR01.GaleTenLPGrid
public import RankCompetition.NR01.GaleTenBudget92

/-!
# Remaining cuts of roster row 92
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 150000
namespace RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan92

private def exceptions0 : List Trial := [
  ⟨265, [79,118,124,143,155,158,179,182,188,199,205,217,230,236,241,248,283,286,307,345,348,369,419,481,587,590,598,626,707,738,779,782,790,818,841,844,852,880,899,930,961,992], 207055, [217340,559011,549724,410097,549662,213238,21663,559073], []⟩,
  ⟨368, [79,118,124,143,155,158,179,182,205,217,241,248,283,286,307,331,334,342,345,348,369,370,419,481,572,583,614,620,647,668,678,692,696,709,716,744,835,866,899,930,961,992], 92510, [176828,559011,534221,42233,410035,198863,559073], [120272]⟩,
  ⟨748, [118,124,143,155,158,179,182,188,199,205,217,230,236,241,248,283,286,307,342,348,370,419,482,527,583,589,601,625,707,737,779,782,793,817,838,844,856,880,899,929,962,992], 217340, [268047,560035,299382,75983,672497,329561,21663,560098,545628,43198], [115649,156289]⟩,
  ⟨995, [118,124,143,155,158,179,182,188,199,205,217,230,236,241,248,286,307,342,348,370,419,451,482,527,539,583,589,601,625,737,782,787,794,817,835,838,844,856,880,929,961,992], 217340, [362465,272155,75983,299382,545566,410035,268103], [161217]⟩
]

private theorem finish0 : Cleaned 92 parcel0 :=
  ⟨exceptions0,by decide +kernel⟩

private def exceptions1 : List Trial := [

]

private theorem finish1 : Cleaned 92 parcel1 :=
  ⟨exceptions1,by decide +kernel⟩

private def exceptions2 : List Trial := [

]

private theorem finish2 : Cleaned 92 parcel2 :=
  ⟨exceptions2,by decide +kernel⟩

theorem complete : Completed 92 :=
  ⟨parcels,prepared,
    (cleaned_cons finish0 (cleaned_cons finish1 (cleaned_cons finish2 (cleaned_nil 92))))⟩

end RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan92
