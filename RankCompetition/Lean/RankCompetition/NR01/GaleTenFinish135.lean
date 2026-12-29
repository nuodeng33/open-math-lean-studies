module

public import RankCompetition.NR01.GaleTenLPGrid
public import RankCompetition.NR01.GaleTenBudget135

/-!
# Remaining cuts of roster row 135
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 150000
namespace RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan135

private def exceptions0 : List Trial := [
  ⟨123, [79,93,94,122,143,157,158,185,186,199,203,229,230,233,234,313,341,342,345,357,358,361,421,626,632,661,662,678,689,690,789,790,806,817,824,850,856,866,872,901,929,932], 209103, [377720,563109,53942,594774,213242], [170250]⟩,
  ⟨125, [79,93,94,143,157,158,182,185,186,199,203,229,230,233,234,313,341,342,345,357,358,361,421,566,570,602,618,661,689,692,789,790,806,817,824,850,856,866,872,901,929,932], 209103, [563109,273242,115065,658102,45246,594774,534329], [170243]⟩,
  ⟨317, [79,93,94,122,143,157,199,203,229,230,233,234,313,341,342,345,357,361,370,376,405,421,542,569,570,614,654,665,668,678,681,682,790,817,818,838,866,868,913,916,929,932], 209103, [301926,116089,181169,530077,459237], [152324]⟩,
  ⟨807, [79,93,94,122,143,157,158,185,186,199,203,229,230,233,234,341,342,345,357,358,405,421,433,569,617,626,632,662,678,690,790,793,806,817,841,850,856,865,866,916,932,944], 209103, [608089,396198,53685,535162,213242,594790,396182], [166154]⟩,
  ⟨809, [79,93,94,143,157,158,182,185,186,199,203,229,230,233,234,341,342,345,357,358,405,421,433,566,569,570,602,617,618,692,790,793,806,817,841,850,856,865,866,916,932,944], 209103, [316340,608089,115322,594790,45246], [166147]⟩
]

private theorem finish0 : Cleaned 135 parcel0 :=
  ⟨exceptions0,by decide +kernel⟩

private def exceptions1 : List Trial := [

]

private theorem finish1 : Cleaned 135 parcel1 :=
  ⟨exceptions1,by decide +kernel⟩

private def exceptions2 : List Trial := [
  ⟨76, [79,93,94,143,157,158,182,199,203,229,230,233,310,341,345,357,358,361,405,421,433,436,598,602,665,666,681,689,690,714,738,744,790,793,809,817,818,838,852,856,866,872], 209103, [346966,54709,58169,591593,274781], [156936]⟩
]

private theorem finish2 : Cleaned 135 parcel2 :=
  ⟨exceptions2,by decide +kernel⟩

private def exceptions3 : List Trial := [

]

private theorem finish3 : Cleaned 135 parcel3 :=
  ⟨exceptions3,by decide +kernel⟩

theorem complete : Completed 135 :=
  ⟨parcels,prepared,
    (cleaned_cons finish0 (cleaned_cons finish1 (cleaned_cons finish2 (cleaned_cons finish3 (cleaned_nil 135)))))⟩

end RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan135
