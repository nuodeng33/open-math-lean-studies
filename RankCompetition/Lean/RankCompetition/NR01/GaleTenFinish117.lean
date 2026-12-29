module

public import RankCompetition.NR01.GaleTenLPGrid
public import RankCompetition.NR01.GaleTenBudget117

/-!
# Remaining cuts of roster row 117
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 150000
namespace RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan117

private def exceptions0 : List Trial := [
  ⟨118, [79,94,121,122,143,157,158,185,186,199,203,229,230,233,234,285,333,345,357,358,369,370,421,598,604,661,662,678,689,690,789,796,806,817,818,838,844,850,856,901,929,932], 209103, [563109,349020,623474,213241,53942], [170378]⟩,
  ⟨812, [79,94,143,157,158,182,185,186,199,203,229,230,233,234,285,333,342,348,357,358,405,421,433,566,569,570,602,617,618,692,790,793,806,817,841,850,856,865,866,916,932,944], 209103, [316340,83801,115322,594790,83293,401821,303929], [166146]⟩,
  ⟨940, [79,94,121,122,143,157,158,185,186,199,203,229,230,233,234,345,357,358,369,370,405,421,433,541,589,598,604,662,678,690,789,793,806,818,837,838,841,850,856,916,932,944], 209103, [608089,396198,53685,283478,213241,623462,396210], [166282]⟩
]

private theorem finish0 : Cleaned 117 parcel0 :=
  ⟨exceptions0,by decide +kernel⟩

private def exceptions1 : List Trial := [
  ⟨373, [79,94,143,157,158,182,185,186,199,203,230,233,234,285,310,333,342,345,348,358,405,433,436,569,570,601,602,617,618,709,737,740,817,818,837,849,850,866,868,901,929,932], 209103, [87389,672689,531302,664297,45246,19615,115062,38629], [62086]⟩
]

private theorem finish1 : Cleaned 117 parcel1 :=
  ⟨exceptions1,by decide +kernel⟩

private def exceptions2 : List Trial := [

]

private theorem finish2 : Cleaned 117 parcel2 :=
  ⟨exceptions2,by decide +kernel⟩

private def exceptions3 : List Trial := [

]

private theorem finish3 : Cleaned 117 parcel3 :=
  ⟨exceptions3,by decide +kernel⟩

theorem complete : Completed 117 :=
  ⟨parcels,prepared,
    (cleaned_cons finish0 (cleaned_cons finish1 (cleaned_cons finish2 (cleaned_cons finish3 (cleaned_nil 117)))))⟩

end RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan117
