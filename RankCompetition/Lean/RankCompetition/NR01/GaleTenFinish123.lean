module

public import RankCompetition.NR01.GaleTenLPGrid
public import RankCompetition.NR01.GaleTenBudget123

/-!
# Remaining cuts of roster row 123
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 150000
namespace RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan123

private def exceptions0 : List Trial := [
  ⟨748, [79,94,143,157,158,181,182,185,186,199,203,230,233,234,285,309,310,333,342,348,421,453,481,569,570,602,614,617,618,740,793,806,817,818,838,841,850,856,865,932,964,992], 209103, [365540,303929,545622,410037,303977,45245,83293], [162114]⟩
]

private theorem finish0 : Cleaned 123 parcel0 :=
  ⟨exceptions0,by decide +kernel⟩

private def exceptions1 : List Trial := [
  ⟨559, [79,94,121,122,143,157,158,185,186,199,203,230,233,234,285,333,345,358,369,370,453,481,484,598,604,661,662,678,689,690,789,796,806,817,818,838,844,850,856,901,929,932], 209103, [349020,410545,623462,303481,410517,213241,38373], [170378]⟩
]

private theorem finish1 : Cleaned 123 parcel1 :=
  ⟨exceptions1,by decide +kernel⟩

private def exceptions2 : List Trial := [

]

private theorem finish2 : Cleaned 123 parcel2 :=
  ⟨exceptions2,by decide +kernel⟩

private def exceptions3 : List Trial := [

]

private theorem finish3 : Cleaned 123 parcel3 :=
  ⟨exceptions3,by decide +kernel⟩

theorem complete : Completed 123 :=
  ⟨parcels,prepared,
    (cleaned_cons finish0 (cleaned_cons finish1 (cleaned_cons finish2 (cleaned_cons finish3 (cleaned_nil 123)))))⟩

end RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan123
