import SevenNormThenRingPilot

-- SevenDirectCubeFVec.lean
section
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

theorem sevenCubeFRow00 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitF[0]! v = (sevenLiteralVec (n:=25) sevenCubeLitA v) (0:Fin 25) + v 22 * zeroPad (sevenLiteralVec (n:=21) sevenCubeLitB v) (0:ℕ) + zeroPad (sevenLiteralVec (n:=13) sevenCubeLitO v) (0:ℕ) := by
  change v 946 = _
  have h946 := hg 946 (.add 28 910) (by decide +kernel)
  have h910 := hg 910 (.add 592 909) (by decide +kernel)
  have h909 := hg 909 (.mul 22 868) (by decide +kernel)
  simp only [graphOpReal] at h946 h910 h909
  simp only [h946,h910,h909]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitA,sevenCubeLitB,sevenCubeLitO,zeroPad]

theorem sevenCubeFRow01 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitF[1]! v = (sevenLiteralVec (n:=25) sevenCubeLitA v) (1:Fin 25) + v 22 * zeroPad (sevenLiteralVec (n:=21) sevenCubeLitB v) (1:ℕ) + zeroPad (sevenLiteralVec (n:=13) sevenCubeLitO v) (1:ℕ) := by
  change v 27 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitA,sevenCubeLitB,sevenCubeLitO,zeroPad]

theorem sevenCubeFRow02 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitF[2]! v = (sevenLiteralVec (n:=25) sevenCubeLitA v) (2:Fin 25) + v 22 * zeroPad (sevenLiteralVec (n:=21) sevenCubeLitB v) (2:ℕ) + zeroPad (sevenLiteralVec (n:=13) sevenCubeLitO v) (2:ℕ) := by
  change v 947 = _
  have h947 := hg 947 (.add 26 912) (by decide +kernel)
  have h912 := hg 912 (.add 594 911) (by decide +kernel)
  have h911 := hg 911 (.mul 22 870) (by decide +kernel)
  simp only [graphOpReal] at h947 h912 h911
  simp only [h947,h912,h911]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitA,sevenCubeLitB,sevenCubeLitO,zeroPad]

theorem sevenCubeFRow03 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitF[3]! v = (sevenLiteralVec (n:=25) sevenCubeLitA v) (3:Fin 25) + v 22 * zeroPad (sevenLiteralVec (n:=21) sevenCubeLitB v) (3:ℕ) + zeroPad (sevenLiteralVec (n:=13) sevenCubeLitO v) (3:ℕ) := by
  change v 948 = _
  have h948 := hg 948 (.add 906 914) (by decide +kernel)
  have h914 := hg 914 (.add 596 913) (by decide +kernel)
  have h913 := hg 913 (.mul 22 872) (by decide +kernel)
  simp only [graphOpReal] at h948 h914 h913
  simp only [h948,h914,h913]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitA,sevenCubeLitB,sevenCubeLitO,zeroPad]

theorem sevenCubeFRow04 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitF[4]! v = (sevenLiteralVec (n:=25) sevenCubeLitA v) (4:Fin 25) + v 22 * zeroPad (sevenLiteralVec (n:=21) sevenCubeLitB v) (4:ℕ) + zeroPad (sevenLiteralVec (n:=13) sevenCubeLitO v) (4:ℕ) := by
  change v 949 = _
  have h949 := hg 949 (.add 25 916) (by decide +kernel)
  have h916 := hg 916 (.add 598 915) (by decide +kernel)
  have h915 := hg 915 (.mul 22 874) (by decide +kernel)
  simp only [graphOpReal] at h949 h916 h915
  simp only [h949,h916,h915]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitA,sevenCubeLitB,sevenCubeLitO,zeroPad]

theorem sevenCubeFRow05 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitF[5]! v = (sevenLiteralVec (n:=25) sevenCubeLitA v) (5:Fin 25) + v 22 * zeroPad (sevenLiteralVec (n:=21) sevenCubeLitB v) (5:ℕ) + zeroPad (sevenLiteralVec (n:=13) sevenCubeLitO v) (5:ℕ) := by
  change v 950 = _
  have h950 := hg 950 (.add 907 918) (by decide +kernel)
  have h918 := hg 918 (.add 600 917) (by decide +kernel)
  have h917 := hg 917 (.mul 22 876) (by decide +kernel)
  simp only [graphOpReal] at h950 h918 h917
  simp only [h950,h918,h917]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitA,sevenCubeLitB,sevenCubeLitO,zeroPad]

theorem sevenCubeFRow06 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitF[6]! v = (sevenLiteralVec (n:=25) sevenCubeLitA v) (6:Fin 25) + v 22 * zeroPad (sevenLiteralVec (n:=21) sevenCubeLitB v) (6:ℕ) + zeroPad (sevenLiteralVec (n:=13) sevenCubeLitO v) (6:ℕ) := by
  change v 951 = _
  have h951 := hg 951 (.add 908 920) (by decide +kernel)
  have h920 := hg 920 (.add 602 919) (by decide +kernel)
  have h919 := hg 919 (.mul 22 878) (by decide +kernel)
  simp only [graphOpReal] at h951 h920 h919
  simp only [h951,h920,h919]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitA,sevenCubeLitB,sevenCubeLitO,zeroPad]

theorem sevenCubeFRow07 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitF[7]! v = (sevenLiteralVec (n:=25) sevenCubeLitA v) (7:Fin 25) + v 22 * zeroPad (sevenLiteralVec (n:=21) sevenCubeLitB v) (7:ℕ) + zeroPad (sevenLiteralVec (n:=13) sevenCubeLitO v) (7:ℕ) := by
  change v 952 = _
  have h952 := hg 952 (.add 903 922) (by decide +kernel)
  have h922 := hg 922 (.add 604 921) (by decide +kernel)
  have h921 := hg 921 (.mul 22 880) (by decide +kernel)
  simp only [graphOpReal] at h952 h922 h921
  simp only [h952,h922,h921]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitA,sevenCubeLitB,sevenCubeLitO,zeroPad]

theorem sevenCubeFRow08 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitF[8]! v = (sevenLiteralVec (n:=25) sevenCubeLitA v) (8:Fin 25) + v 22 * zeroPad (sevenLiteralVec (n:=21) sevenCubeLitB v) (8:ℕ) + zeroPad (sevenLiteralVec (n:=13) sevenCubeLitO v) (8:ℕ) := by
  change v 953 = _
  have h953 := hg 953 (.add 24 924) (by decide +kernel)
  have h924 := hg 924 (.add 606 923) (by decide +kernel)
  have h923 := hg 923 (.mul 22 882) (by decide +kernel)
  simp only [graphOpReal] at h953 h924 h923
  simp only [h953,h924,h923]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitA,sevenCubeLitB,sevenCubeLitO,zeroPad]

theorem sevenCubeFRow09 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitF[9]! v = (sevenLiteralVec (n:=25) sevenCubeLitA v) (9:Fin 25) + v 22 * zeroPad (sevenLiteralVec (n:=21) sevenCubeLitB v) (9:ℕ) + zeroPad (sevenLiteralVec (n:=13) sevenCubeLitO v) (9:ℕ) := by
  change v 954 = _
  have h954 := hg 954 (.add 904 926) (by decide +kernel)
  have h926 := hg 926 (.add 608 925) (by decide +kernel)
  have h925 := hg 925 (.mul 22 884) (by decide +kernel)
  simp only [graphOpReal] at h954 h926 h925
  simp only [h954,h926,h925]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitA,sevenCubeLitB,sevenCubeLitO,zeroPad]

theorem sevenCubeFRow10 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitF[10]! v = (sevenLiteralVec (n:=25) sevenCubeLitA v) (10:Fin 25) + v 22 * zeroPad (sevenLiteralVec (n:=21) sevenCubeLitB v) (10:ℕ) + zeroPad (sevenLiteralVec (n:=13) sevenCubeLitO v) (10:ℕ) := by
  change v 955 = _
  have h955 := hg 955 (.add 905 928) (by decide +kernel)
  have h928 := hg 928 (.add 610 927) (by decide +kernel)
  have h927 := hg 927 (.mul 22 886) (by decide +kernel)
  simp only [graphOpReal] at h955 h928 h927
  simp only [h955,h928,h927]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitA,sevenCubeLitB,sevenCubeLitO,zeroPad]

theorem sevenCubeFRow11 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitF[11]! v = (sevenLiteralVec (n:=25) sevenCubeLitA v) (11:Fin 25) + v 22 * zeroPad (sevenLiteralVec (n:=21) sevenCubeLitB v) (11:ℕ) + zeroPad (sevenLiteralVec (n:=13) sevenCubeLitO v) (11:ℕ) := by
  change v 930 = _
  have h930 := hg 930 (.add 612 929) (by decide +kernel)
  have h929 := hg 929 (.mul 22 888) (by decide +kernel)
  simp only [graphOpReal] at h930 h929
  simp only [h930,h929]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitA,sevenCubeLitB,sevenCubeLitO,zeroPad]

theorem sevenCubeFRow12 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitF[12]! v = (sevenLiteralVec (n:=25) sevenCubeLitA v) (12:Fin 25) + v 22 * zeroPad (sevenLiteralVec (n:=21) sevenCubeLitB v) (12:ℕ) + zeroPad (sevenLiteralVec (n:=13) sevenCubeLitO v) (12:ℕ) := by
  change v 956 = _
  have h956 := hg 956 (.add 23 932) (by decide +kernel)
  have h932 := hg 932 (.add 614 931) (by decide +kernel)
  have h931 := hg 931 (.mul 22 890) (by decide +kernel)
  simp only [graphOpReal] at h956 h932 h931
  simp only [h956,h932,h931]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitA,sevenCubeLitB,sevenCubeLitO,zeroPad]

theorem sevenCubeFRow13 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitF[13]! v = (sevenLiteralVec (n:=25) sevenCubeLitA v) (13:Fin 25) + v 22 * zeroPad (sevenLiteralVec (n:=21) sevenCubeLitB v) (13:ℕ) + zeroPad (sevenLiteralVec (n:=13) sevenCubeLitO v) (13:ℕ) := by
  change v 934 = _
  have h934 := hg 934 (.add 616 933) (by decide +kernel)
  have h933 := hg 933 (.mul 22 892) (by decide +kernel)
  simp only [graphOpReal] at h934 h933
  simp only [h934,h933]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitA,sevenCubeLitB,sevenCubeLitO,zeroPad]

theorem sevenCubeFRow14 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitF[14]! v = (sevenLiteralVec (n:=25) sevenCubeLitA v) (14:Fin 25) + v 22 * zeroPad (sevenLiteralVec (n:=21) sevenCubeLitB v) (14:ℕ) + zeroPad (sevenLiteralVec (n:=13) sevenCubeLitO v) (14:ℕ) := by
  change v 936 = _
  have h936 := hg 936 (.add 618 935) (by decide +kernel)
  have h935 := hg 935 (.mul 22 894) (by decide +kernel)
  simp only [graphOpReal] at h936 h935
  simp only [h936,h935]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitA,sevenCubeLitB,sevenCubeLitO,zeroPad]

theorem sevenCubeFRow15 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitF[15]! v = (sevenLiteralVec (n:=25) sevenCubeLitA v) (15:Fin 25) + v 22 * zeroPad (sevenLiteralVec (n:=21) sevenCubeLitB v) (15:ℕ) + zeroPad (sevenLiteralVec (n:=13) sevenCubeLitO v) (15:ℕ) := by
  change v 938 = _
  have h938 := hg 938 (.add 298 937) (by decide +kernel)
  have h937 := hg 937 (.mul 22 762) (by decide +kernel)
  simp only [graphOpReal] at h938 h937
  simp only [h938,h937]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitA,sevenCubeLitB,sevenCubeLitO,zeroPad]

theorem sevenCubeFRow16 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitF[16]! v = (sevenLiteralVec (n:=25) sevenCubeLitA v) (16:Fin 25) + v 22 * zeroPad (sevenLiteralVec (n:=21) sevenCubeLitB v) (16:ℕ) + zeroPad (sevenLiteralVec (n:=13) sevenCubeLitO v) (16:ℕ) := by
  change v 940 = _
  have h940 := hg 940 (.add 620 939) (by decide +kernel)
  have h939 := hg 939 (.mul 22 896) (by decide +kernel)
  simp only [graphOpReal] at h940 h939
  simp only [h940,h939]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitA,sevenCubeLitB,sevenCubeLitO,zeroPad]

theorem sevenCubeFRow17 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitF[17]! v = (sevenLiteralVec (n:=25) sevenCubeLitA v) (17:Fin 25) + v 22 * zeroPad (sevenLiteralVec (n:=21) sevenCubeLitB v) (17:ℕ) + zeroPad (sevenLiteralVec (n:=13) sevenCubeLitO v) (17:ℕ) := by
  change v 942 = _
  have h942 := hg 942 (.add 300 941) (by decide +kernel)
  have h941 := hg 941 (.mul 22 764) (by decide +kernel)
  simp only [graphOpReal] at h942 h941
  simp only [h942,h941]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitA,sevenCubeLitB,sevenCubeLitO,zeroPad]

theorem sevenCubeFRow18 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitF[18]! v = (sevenLiteralVec (n:=25) sevenCubeLitA v) (18:Fin 25) + v 22 * zeroPad (sevenLiteralVec (n:=21) sevenCubeLitB v) (18:ℕ) + zeroPad (sevenLiteralVec (n:=13) sevenCubeLitO v) (18:ℕ) := by
  change v 944 = _
  have h944 := hg 944 (.add 301 943) (by decide +kernel)
  have h943 := hg 943 (.mul 22 765) (by decide +kernel)
  simp only [graphOpReal] at h944 h943
  simp only [h944,h943]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitA,sevenCubeLitB,sevenCubeLitO,zeroPad]

theorem sevenCubeFRow19 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitF[19]! v = (sevenLiteralVec (n:=25) sevenCubeLitA v) (19:Fin 25) + v 22 * zeroPad (sevenLiteralVec (n:=21) sevenCubeLitB v) (19:ℕ) + zeroPad (sevenLiteralVec (n:=13) sevenCubeLitO v) (19:ℕ) := by
  change v 302 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitA,sevenCubeLitB,sevenCubeLitO,zeroPad]

theorem sevenCubeFRow20 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitF[20]! v = (sevenLiteralVec (n:=25) sevenCubeLitA v) (20:Fin 25) + v 22 * zeroPad (sevenLiteralVec (n:=21) sevenCubeLitB v) (20:ℕ) + zeroPad (sevenLiteralVec (n:=13) sevenCubeLitO v) (20:ℕ) := by
  change v 945 = _
  have h945 := hg 945 (.add 22 303) (by decide +kernel)
  simp only [graphOpReal] at h945
  simp only [h945]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitA,sevenCubeLitB,sevenCubeLitO,zeroPad]

theorem sevenCubeFRow21 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitF[21]! v = (sevenLiteralVec (n:=25) sevenCubeLitA v) (21:Fin 25) + v 22 * zeroPad (sevenLiteralVec (n:=21) sevenCubeLitB v) (21:ℕ) + zeroPad (sevenLiteralVec (n:=13) sevenCubeLitO v) (21:ℕ) := by
  change v 304 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitA,sevenCubeLitB,sevenCubeLitO,zeroPad]

theorem sevenCubeFRow22 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitF[22]! v = (sevenLiteralVec (n:=25) sevenCubeLitA v) (22:Fin 25) + v 22 * zeroPad (sevenLiteralVec (n:=21) sevenCubeLitB v) (22:ℕ) + zeroPad (sevenLiteralVec (n:=13) sevenCubeLitO v) (22:ℕ) := by
  change v 305 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitA,sevenCubeLitB,sevenCubeLitO,zeroPad]

theorem sevenCubeFRow23 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitF[23]! v = (sevenLiteralVec (n:=25) sevenCubeLitA v) (23:Fin 25) + v 22 * zeroPad (sevenLiteralVec (n:=21) sevenCubeLitB v) (23:ℕ) + zeroPad (sevenLiteralVec (n:=13) sevenCubeLitO v) (23:ℕ) := by
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitA,sevenCubeLitB,sevenCubeLitO,zeroPad,sevenCubeLitF,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenCubeFRow24 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitF[24]! v = (sevenLiteralVec (n:=25) sevenCubeLitA v) (24:Fin 25) + v 22 * zeroPad (sevenLiteralVec (n:=21) sevenCubeLitB v) (24:ℕ) + zeroPad (sevenLiteralVec (n:=13) sevenCubeLitO v) (24:ℕ) := by
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitA,sevenCubeLitB,sevenCubeLitO,zeroPad,sevenCubeLitF,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenCubeFActualVec (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenLiteralVec (n:=25) sevenCubeLitF v =
      (fun i : Fin 25 => (sevenLiteralVec (n:=25) sevenCubeLitA v) i + v 22 * zeroPad (sevenLiteralVec (n:=21) sevenCubeLitB v) i.val + zeroPad (sevenLiteralVec (n:=13) sevenCubeLitO v) i.val) := by
  funext i
  fin_cases i
  · exact sevenCubeFRow00 x v hg
  · exact sevenCubeFRow01 x v hg
  · exact sevenCubeFRow02 x v hg
  · exact sevenCubeFRow03 x v hg
  · exact sevenCubeFRow04 x v hg
  · exact sevenCubeFRow05 x v hg
  · exact sevenCubeFRow06 x v hg
  · exact sevenCubeFRow07 x v hg
  · exact sevenCubeFRow08 x v hg
  · exact sevenCubeFRow09 x v hg
  · exact sevenCubeFRow10 x v hg
  · exact sevenCubeFRow11 x v hg
  · exact sevenCubeFRow12 x v hg
  · exact sevenCubeFRow13 x v hg
  · exact sevenCubeFRow14 x v hg
  · exact sevenCubeFRow15 x v hg
  · exact sevenCubeFRow16 x v hg
  · exact sevenCubeFRow17 x v hg
  · exact sevenCubeFRow18 x v hg
  · exact sevenCubeFRow19 x v hg
  · exact sevenCubeFRow20 x v hg
  · exact sevenCubeFRow21 x v hg
  · exact sevenCubeFRow22 x v hg
  · exact sevenCubeFRow23 x v hg
  · exact sevenCubeFRow24 x v hg

#print axioms sevenCubeFActualVec
end
end ChapterSixVolume
end

-- SevenDirectCubeGVec.lean
section
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

theorem sevenCubeGRow00 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitG[0]! v = (sevenLiteralVec (n:=21) sevenCubeLitB v) (0:Fin 21) + zeroPad (sevenLiteralVec (n:=13) sevenCubeLitP v) (0:ℕ) := by
  change v 969 = _
  have h969 := hg 969 (.add 34 868) (by decide +kernel)
  simp only [graphOpReal] at h969
  simp only [h969]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitB,sevenCubeLitP,zeroPad]

theorem sevenCubeGRow01 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitG[1]! v = (sevenLiteralVec (n:=21) sevenCubeLitB v) (1:Fin 21) + zeroPad (sevenLiteralVec (n:=13) sevenCubeLitP v) (1:ℕ) := by
  change v 33 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitB,sevenCubeLitP,zeroPad]

theorem sevenCubeGRow02 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitG[2]! v = (sevenLiteralVec (n:=21) sevenCubeLitB v) (2:Fin 21) + zeroPad (sevenLiteralVec (n:=13) sevenCubeLitP v) (2:ℕ) := by
  change v 970 = _
  have h970 := hg 970 (.add 32 870) (by decide +kernel)
  simp only [graphOpReal] at h970
  simp only [h970]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitB,sevenCubeLitP,zeroPad]

theorem sevenCubeGRow03 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitG[3]! v = (sevenLiteralVec (n:=21) sevenCubeLitB v) (3:Fin 21) + zeroPad (sevenLiteralVec (n:=13) sevenCubeLitP v) (3:ℕ) := by
  change v 971 = _
  have h971 := hg 971 (.add 872 966) (by decide +kernel)
  simp only [graphOpReal] at h971
  simp only [h971]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitB,sevenCubeLitP,zeroPad]

theorem sevenCubeGRow04 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitG[4]! v = (sevenLiteralVec (n:=21) sevenCubeLitB v) (4:Fin 21) + zeroPad (sevenLiteralVec (n:=13) sevenCubeLitP v) (4:ℕ) := by
  change v 972 = _
  have h972 := hg 972 (.add 31 874) (by decide +kernel)
  simp only [graphOpReal] at h972
  simp only [h972]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitB,sevenCubeLitP,zeroPad]

theorem sevenCubeGRow05 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitG[5]! v = (sevenLiteralVec (n:=21) sevenCubeLitB v) (5:Fin 21) + zeroPad (sevenLiteralVec (n:=13) sevenCubeLitP v) (5:ℕ) := by
  change v 973 = _
  have h973 := hg 973 (.add 876 967) (by decide +kernel)
  simp only [graphOpReal] at h973
  simp only [h973]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitB,sevenCubeLitP,zeroPad]

theorem sevenCubeGRow06 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitG[6]! v = (sevenLiteralVec (n:=21) sevenCubeLitB v) (6:Fin 21) + zeroPad (sevenLiteralVec (n:=13) sevenCubeLitP v) (6:ℕ) := by
  change v 974 = _
  have h974 := hg 974 (.add 878 968) (by decide +kernel)
  simp only [graphOpReal] at h974
  simp only [h974]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitB,sevenCubeLitP,zeroPad]

theorem sevenCubeGRow07 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitG[7]! v = (sevenLiteralVec (n:=21) sevenCubeLitB v) (7:Fin 21) + zeroPad (sevenLiteralVec (n:=13) sevenCubeLitP v) (7:ℕ) := by
  change v 975 = _
  have h975 := hg 975 (.add 880 963) (by decide +kernel)
  simp only [graphOpReal] at h975
  simp only [h975]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitB,sevenCubeLitP,zeroPad]

theorem sevenCubeGRow08 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitG[8]! v = (sevenLiteralVec (n:=21) sevenCubeLitB v) (8:Fin 21) + zeroPad (sevenLiteralVec (n:=13) sevenCubeLitP v) (8:ℕ) := by
  change v 976 = _
  have h976 := hg 976 (.add 30 882) (by decide +kernel)
  simp only [graphOpReal] at h976
  simp only [h976]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitB,sevenCubeLitP,zeroPad]

theorem sevenCubeGRow09 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitG[9]! v = (sevenLiteralVec (n:=21) sevenCubeLitB v) (9:Fin 21) + zeroPad (sevenLiteralVec (n:=13) sevenCubeLitP v) (9:ℕ) := by
  change v 977 = _
  have h977 := hg 977 (.add 884 964) (by decide +kernel)
  simp only [graphOpReal] at h977
  simp only [h977]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitB,sevenCubeLitP,zeroPad]

theorem sevenCubeGRow10 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitG[10]! v = (sevenLiteralVec (n:=21) sevenCubeLitB v) (10:Fin 21) + zeroPad (sevenLiteralVec (n:=13) sevenCubeLitP v) (10:ℕ) := by
  change v 978 = _
  have h978 := hg 978 (.add 886 965) (by decide +kernel)
  simp only [graphOpReal] at h978
  simp only [h978]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitB,sevenCubeLitP,zeroPad]

theorem sevenCubeGRow11 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitG[11]! v = (sevenLiteralVec (n:=21) sevenCubeLitB v) (11:Fin 21) + zeroPad (sevenLiteralVec (n:=13) sevenCubeLitP v) (11:ℕ) := by
  change v 888 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitB,sevenCubeLitP,zeroPad]

theorem sevenCubeGRow12 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitG[12]! v = (sevenLiteralVec (n:=21) sevenCubeLitB v) (12:Fin 21) + zeroPad (sevenLiteralVec (n:=13) sevenCubeLitP v) (12:ℕ) := by
  change v 979 = _
  have h979 := hg 979 (.add 29 890) (by decide +kernel)
  simp only [graphOpReal] at h979
  simp only [h979]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitB,sevenCubeLitP,zeroPad]

theorem sevenCubeGRow13 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitG[13]! v = (sevenLiteralVec (n:=21) sevenCubeLitB v) (13:Fin 21) + zeroPad (sevenLiteralVec (n:=13) sevenCubeLitP v) (13:ℕ) := by
  change v 892 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitB,sevenCubeLitP,zeroPad]

theorem sevenCubeGRow14 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitG[14]! v = (sevenLiteralVec (n:=21) sevenCubeLitB v) (14:Fin 21) + zeroPad (sevenLiteralVec (n:=13) sevenCubeLitP v) (14:ℕ) := by
  change v 894 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitB,sevenCubeLitP,zeroPad]

theorem sevenCubeGRow15 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitG[15]! v = (sevenLiteralVec (n:=21) sevenCubeLitB v) (15:Fin 21) + zeroPad (sevenLiteralVec (n:=13) sevenCubeLitP v) (15:ℕ) := by
  change v 762 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitB,sevenCubeLitP,zeroPad]

theorem sevenCubeGRow16 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitG[16]! v = (sevenLiteralVec (n:=21) sevenCubeLitB v) (16:Fin 21) + zeroPad (sevenLiteralVec (n:=13) sevenCubeLitP v) (16:ℕ) := by
  change v 896 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitB,sevenCubeLitP,zeroPad]

theorem sevenCubeGRow17 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitG[17]! v = (sevenLiteralVec (n:=21) sevenCubeLitB v) (17:Fin 21) + zeroPad (sevenLiteralVec (n:=13) sevenCubeLitP v) (17:ℕ) := by
  change v 764 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitB,sevenCubeLitP,zeroPad]

theorem sevenCubeGRow18 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitG[18]! v = (sevenLiteralVec (n:=21) sevenCubeLitB v) (18:Fin 21) + zeroPad (sevenLiteralVec (n:=13) sevenCubeLitP v) (18:ℕ) := by
  change v 765 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitB,sevenCubeLitP,zeroPad]

theorem sevenCubeGRow19 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitG[19]! v = (sevenLiteralVec (n:=21) sevenCubeLitB v) (19:Fin 21) + zeroPad (sevenLiteralVec (n:=13) sevenCubeLitP v) (19:ℕ) := by
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitB,sevenCubeLitP,zeroPad,sevenCubeLitG,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenCubeGRow20 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitG[20]! v = (sevenLiteralVec (n:=21) sevenCubeLitB v) (20:Fin 21) + zeroPad (sevenLiteralVec (n:=13) sevenCubeLitP v) (20:ℕ) := by
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitB,sevenCubeLitP,zeroPad,sevenCubeLitG,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenCubeGActualVec (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenLiteralVec (n:=21) sevenCubeLitG v =
      (fun i : Fin 21 => (sevenLiteralVec (n:=21) sevenCubeLitB v) i + zeroPad (sevenLiteralVec (n:=13) sevenCubeLitP v) i.val) := by
  funext i
  fin_cases i
  · exact sevenCubeGRow00 x v hg
  · exact sevenCubeGRow01 x v hg
  · exact sevenCubeGRow02 x v hg
  · exact sevenCubeGRow03 x v hg
  · exact sevenCubeGRow04 x v hg
  · exact sevenCubeGRow05 x v hg
  · exact sevenCubeGRow06 x v hg
  · exact sevenCubeGRow07 x v hg
  · exact sevenCubeGRow08 x v hg
  · exact sevenCubeGRow09 x v hg
  · exact sevenCubeGRow10 x v hg
  · exact sevenCubeGRow11 x v hg
  · exact sevenCubeGRow12 x v hg
  · exact sevenCubeGRow13 x v hg
  · exact sevenCubeGRow14 x v hg
  · exact sevenCubeGRow15 x v hg
  · exact sevenCubeGRow16 x v hg
  · exact sevenCubeGRow17 x v hg
  · exact sevenCubeGRow18 x v hg
  · exact sevenCubeGRow19 x v hg
  · exact sevenCubeGRow20 x v hg

#print axioms sevenCubeGActualVec
end
end ChapterSixVolume
end

-- SevenDirectCubeFGMergedPart00.lean
section
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

theorem sevenCubeFGRow00 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitFG[0]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=25) sevenCubeLitF v) (sevenLiteralVec (n:=21) sevenCubeLitG v) (0:ℕ) := by
  change v 1004 = _
  have h1004 := hg 1004 (.add 980 1003) (by decide +kernel)
  have h1003 := hg 1003 (.mul 37 1001) (by decide +kernel)
  have h1001 := hg 1001 (.mul 27 33) (by decide +kernel)
  have h980 := hg 980 (.mul 946 969) (by decide +kernel)
  simp only [graphOpReal] at h1004 h1003 h1001 h980
  simp only [h1004,h1003,h1001,h980]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitF,sevenCubeLitG,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeFGRow01 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitFG[1]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=25) sevenCubeLitF v) (sevenLiteralVec (n:=21) sevenCubeLitG v) (1:ℕ) := by
  change v 1000 = _
  have h1000 := hg 1000 (.add 981 999) (by decide +kernel)
  have h999 := hg 999 (.mul 27 969) (by decide +kernel)
  have h981 := hg 981 (.mul 33 946) (by decide +kernel)
  simp only [graphOpReal] at h1000 h999 h981
  simp only [h1000,h999,h981]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitF,sevenCubeLitG,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeFGRow02 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitFG[2]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=25) sevenCubeLitF v) (sevenLiteralVec (n:=21) sevenCubeLitG v) (2:ℕ) := by
  change v 1097 = _
  have h1097 := hg 1097 (.add 1055 1096) (by decide +kernel)
  have h1096 := hg 1096 (.mul 37 1094) (by decide +kernel)
  have h1094 := hg 1094 (.mul 33 948) (by decide +kernel)
  have h1055 := hg 1055 (.add 1010 1054) (by decide +kernel)
  have h1054 := hg 1054 (.mul 947 969) (by decide +kernel)
  have h1010 := hg 1010 (.add 1002 1009) (by decide +kernel)
  have h1009 := hg 1009 (.mul 37 1007) (by decide +kernel)
  have h1007 := hg 1007 (.mul 27 971) (by decide +kernel)
  have h1002 := hg 1002 (.add 982 1001) (by decide +kernel)
  have h1001 := hg 1001 (.mul 27 33) (by decide +kernel)
  have h982 := hg 982 (.mul 946 970) (by decide +kernel)
  simp only [graphOpReal] at h1097 h1096 h1094 h1055 h1054 h1010 h1009 h1007 h1002 h1001 h982
  simp only [h1097,h1096,h1094,h1055,h1054,h1010,h1009,h1007,h1002,h1001,h982]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitF,sevenCubeLitG,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeFGRow03 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitFG[3]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=25) sevenCubeLitF v) (sevenLiteralVec (n:=21) sevenCubeLitG v) (3:ℕ) := by
  change v 1093 = _
  have h1093 := hg 1093 (.add 1057 1092) (by decide +kernel)
  have h1092 := hg 1092 (.mul 948 969) (by decide +kernel)
  have h1057 := hg 1057 (.add 1006 1056) (by decide +kernel)
  have h1056 := hg 1056 (.mul 33 947) (by decide +kernel)
  have h1006 := hg 1006 (.add 983 1005) (by decide +kernel)
  have h1005 := hg 1005 (.mul 27 970) (by decide +kernel)
  have h983 := hg 983 (.mul 946 971) (by decide +kernel)
  simp only [graphOpReal] at h1093 h1092 h1057 h1056 h1006 h1005 h983
  simp only [h1093,h1092,h1057,h1056,h1006,h1005,h983]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitF,sevenCubeLitG,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeFGRow04 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitFG[4]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=25) sevenCubeLitF v) (sevenLiteralVec (n:=21) sevenCubeLitG v) (4:ℕ) := by
  change v 1191 = _
  have h1191 := hg 1191 (.add 1149 1190) (by decide +kernel)
  have h1190 := hg 1190 (.mul 37 1188) (by decide +kernel)
  have h1188 := hg 1188 (.mul 33 950) (by decide +kernel)
  have h1149 := hg 1149 (.add 1103 1148) (by decide +kernel)
  have h1148 := hg 1148 (.mul 949 969) (by decide +kernel)
  have h1103 := hg 1103 (.add 1095 1102) (by decide +kernel)
  have h1102 := hg 1102 (.mul 37 1100) (by decide +kernel)
  have h1100 := hg 1100 (.mul 948 971) (by decide +kernel)
  have h1095 := hg 1095 (.add 1059 1094) (by decide +kernel)
  have h1094 := hg 1094 (.mul 33 948) (by decide +kernel)
  have h1059 := hg 1059 (.add 1016 1058) (by decide +kernel)
  have h1058 := hg 1058 (.mul 947 970) (by decide +kernel)
  have h1016 := hg 1016 (.add 1008 1015) (by decide +kernel)
  have h1015 := hg 1015 (.mul 37 1013) (by decide +kernel)
  have h1013 := hg 1013 (.mul 27 973) (by decide +kernel)
  have h1008 := hg 1008 (.add 984 1007) (by decide +kernel)
  have h1007 := hg 1007 (.mul 27 971) (by decide +kernel)
  have h984 := hg 984 (.mul 946 972) (by decide +kernel)
  simp only [graphOpReal] at h1191 h1190 h1188 h1149 h1148 h1103 h1102 h1100 h1095 h1094 h1059 h1058 h1016 h1015 h1013 h1008 h1007 h984
  simp only [h1191,h1190,h1188,h1149,h1148,h1103,h1102,h1100,h1095,h1094,h1059,h1058,h1016,h1015,h1013,h1008,h1007,h984]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitF,sevenCubeLitG,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeFGRow05 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitFG[5]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=25) sevenCubeLitF v) (sevenLiteralVec (n:=21) sevenCubeLitG v) (5:ℕ) := by
  change v 1187 = _
  have h1187 := hg 1187 (.add 1151 1186) (by decide +kernel)
  have h1186 := hg 1186 (.mul 950 969) (by decide +kernel)
  have h1151 := hg 1151 (.add 1099 1150) (by decide +kernel)
  have h1150 := hg 1150 (.mul 33 949) (by decide +kernel)
  have h1099 := hg 1099 (.add 1061 1098) (by decide +kernel)
  have h1098 := hg 1098 (.mul 948 970) (by decide +kernel)
  have h1061 := hg 1061 (.add 1012 1060) (by decide +kernel)
  have h1060 := hg 1060 (.mul 947 971) (by decide +kernel)
  have h1012 := hg 1012 (.add 985 1011) (by decide +kernel)
  have h1011 := hg 1011 (.mul 27 972) (by decide +kernel)
  have h985 := hg 985 (.mul 946 973) (by decide +kernel)
  simp only [graphOpReal] at h1187 h1186 h1151 h1150 h1099 h1098 h1061 h1060 h1012 h1011 h985
  simp only [h1187,h1186,h1151,h1150,h1099,h1098,h1061,h1060,h1012,h1011,h985]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitF,sevenCubeLitG,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeFGRow06 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitFG[6]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=25) sevenCubeLitF v) (sevenLiteralVec (n:=21) sevenCubeLitG v) (6:ℕ) := by
  change v 1285 = _
  have h1285 := hg 1285 (.add 1243 1284) (by decide +kernel)
  have h1284 := hg 1284 (.mul 37 1282) (by decide +kernel)
  have h1282 := hg 1282 (.mul 33 952) (by decide +kernel)
  have h1243 := hg 1243 (.add 1197 1242) (by decide +kernel)
  have h1242 := hg 1242 (.mul 951 969) (by decide +kernel)
  have h1197 := hg 1197 (.add 1189 1196) (by decide +kernel)
  have h1196 := hg 1196 (.mul 37 1194) (by decide +kernel)
  have h1194 := hg 1194 (.mul 950 971) (by decide +kernel)
  have h1189 := hg 1189 (.add 1153 1188) (by decide +kernel)
  have h1188 := hg 1188 (.mul 33 950) (by decide +kernel)
  have h1153 := hg 1153 (.add 1109 1152) (by decide +kernel)
  have h1152 := hg 1152 (.mul 949 970) (by decide +kernel)
  have h1109 := hg 1109 (.add 1101 1108) (by decide +kernel)
  have h1108 := hg 1108 (.mul 37 1106) (by decide +kernel)
  have h1106 := hg 1106 (.mul 948 973) (by decide +kernel)
  have h1101 := hg 1101 (.add 1063 1100) (by decide +kernel)
  have h1100 := hg 1100 (.mul 948 971) (by decide +kernel)
  have h1063 := hg 1063 (.add 1022 1062) (by decide +kernel)
  have h1062 := hg 1062 (.mul 947 972) (by decide +kernel)
  have h1022 := hg 1022 (.add 1014 1021) (by decide +kernel)
  have h1021 := hg 1021 (.mul 37 1019) (by decide +kernel)
  have h1019 := hg 1019 (.mul 27 975) (by decide +kernel)
  have h1014 := hg 1014 (.add 986 1013) (by decide +kernel)
  have h1013 := hg 1013 (.mul 27 973) (by decide +kernel)
  have h986 := hg 986 (.mul 946 974) (by decide +kernel)
  simp only [graphOpReal] at h1285 h1284 h1282 h1243 h1242 h1197 h1196 h1194 h1189 h1188 h1153 h1152 h1109 h1108 h1106 h1101 h1100 h1063 h1062 h1022 h1021 h1019 h1014 h1013 h986
  simp only [h1285,h1284,h1282,h1243,h1242,h1197,h1196,h1194,h1189,h1188,h1153,h1152,h1109,h1108,h1106,h1101,h1100,h1063,h1062,h1022,h1021,h1019,h1014,h1013,h986]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitF,sevenCubeLitG,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeFGRow07 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitFG[7]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=25) sevenCubeLitF v) (sevenLiteralVec (n:=21) sevenCubeLitG v) (7:ℕ) := by
  change v 1281 = _
  have h1281 := hg 1281 (.add 1245 1280) (by decide +kernel)
  have h1280 := hg 1280 (.mul 952 969) (by decide +kernel)
  have h1245 := hg 1245 (.add 1193 1244) (by decide +kernel)
  have h1244 := hg 1244 (.mul 33 951) (by decide +kernel)
  have h1193 := hg 1193 (.add 1155 1192) (by decide +kernel)
  have h1192 := hg 1192 (.mul 950 970) (by decide +kernel)
  have h1155 := hg 1155 (.add 1105 1154) (by decide +kernel)
  have h1154 := hg 1154 (.mul 949 971) (by decide +kernel)
  have h1105 := hg 1105 (.add 1065 1104) (by decide +kernel)
  have h1104 := hg 1104 (.mul 948 972) (by decide +kernel)
  have h1065 := hg 1065 (.add 1018 1064) (by decide +kernel)
  have h1064 := hg 1064 (.mul 947 973) (by decide +kernel)
  have h1018 := hg 1018 (.add 987 1017) (by decide +kernel)
  have h1017 := hg 1017 (.mul 27 974) (by decide +kernel)
  have h987 := hg 987 (.mul 946 975) (by decide +kernel)
  simp only [graphOpReal] at h1281 h1280 h1245 h1244 h1193 h1192 h1155 h1154 h1105 h1104 h1065 h1064 h1018 h1017 h987
  simp only [h1281,h1280,h1245,h1244,h1193,h1192,h1155,h1154,h1105,h1104,h1065,h1064,h1018,h1017,h987]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitF,sevenCubeLitG,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeFGRow08 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitFG[8]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=25) sevenCubeLitF v) (sevenLiteralVec (n:=21) sevenCubeLitG v) (8:ℕ) := by
  change v 1379 = _
  have h1379 := hg 1379 (.add 1337 1378) (by decide +kernel)
  have h1378 := hg 1378 (.mul 37 1376) (by decide +kernel)
  have h1376 := hg 1376 (.mul 33 954) (by decide +kernel)
  have h1337 := hg 1337 (.add 1291 1336) (by decide +kernel)
  have h1336 := hg 1336 (.mul 953 969) (by decide +kernel)
  have h1291 := hg 1291 (.add 1283 1290) (by decide +kernel)
  have h1290 := hg 1290 (.mul 37 1288) (by decide +kernel)
  have h1288 := hg 1288 (.mul 952 971) (by decide +kernel)
  have h1283 := hg 1283 (.add 1247 1282) (by decide +kernel)
  have h1282 := hg 1282 (.mul 33 952) (by decide +kernel)
  have h1247 := hg 1247 (.add 1203 1246) (by decide +kernel)
  have h1246 := hg 1246 (.mul 951 970) (by decide +kernel)
  have h1203 := hg 1203 (.add 1195 1202) (by decide +kernel)
  have h1202 := hg 1202 (.mul 37 1200) (by decide +kernel)
  have h1200 := hg 1200 (.mul 950 973) (by decide +kernel)
  have h1195 := hg 1195 (.add 1157 1194) (by decide +kernel)
  have h1194 := hg 1194 (.mul 950 971) (by decide +kernel)
  have h1157 := hg 1157 (.add 1115 1156) (by decide +kernel)
  have h1156 := hg 1156 (.mul 949 972) (by decide +kernel)
  have h1115 := hg 1115 (.add 1107 1114) (by decide +kernel)
  have h1114 := hg 1114 (.mul 37 1112) (by decide +kernel)
  have h1112 := hg 1112 (.mul 948 975) (by decide +kernel)
  have h1107 := hg 1107 (.add 1067 1106) (by decide +kernel)
  have h1106 := hg 1106 (.mul 948 973) (by decide +kernel)
  have h1067 := hg 1067 (.add 1028 1066) (by decide +kernel)
  have h1066 := hg 1066 (.mul 947 974) (by decide +kernel)
  have h1028 := hg 1028 (.add 1020 1027) (by decide +kernel)
  have h1027 := hg 1027 (.mul 37 1025) (by decide +kernel)
  have h1025 := hg 1025 (.mul 27 977) (by decide +kernel)
  have h1020 := hg 1020 (.add 988 1019) (by decide +kernel)
  have h1019 := hg 1019 (.mul 27 975) (by decide +kernel)
  have h988 := hg 988 (.mul 946 976) (by decide +kernel)
  simp only [graphOpReal] at h1379 h1378 h1376 h1337 h1336 h1291 h1290 h1288 h1283 h1282 h1247 h1246 h1203 h1202 h1200 h1195 h1194 h1157 h1156 h1115 h1114 h1112 h1107 h1106 h1067 h1066 h1028 h1027 h1025 h1020 h1019 h988
  simp only [h1379,h1378,h1376,h1337,h1336,h1291,h1290,h1288,h1283,h1282,h1247,h1246,h1203,h1202,h1200,h1195,h1194,h1157,h1156,h1115,h1114,h1112,h1107,h1106,h1067,h1066,h1028,h1027,h1025,h1020,h1019,h988]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitF,sevenCubeLitG,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeFGRow09 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitFG[9]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=25) sevenCubeLitF v) (sevenLiteralVec (n:=21) sevenCubeLitG v) (9:ℕ) := by
  change v 1375 = _
  have h1375 := hg 1375 (.add 1339 1374) (by decide +kernel)
  have h1374 := hg 1374 (.mul 954 969) (by decide +kernel)
  have h1339 := hg 1339 (.add 1287 1338) (by decide +kernel)
  have h1338 := hg 1338 (.mul 33 953) (by decide +kernel)
  have h1287 := hg 1287 (.add 1249 1286) (by decide +kernel)
  have h1286 := hg 1286 (.mul 952 970) (by decide +kernel)
  have h1249 := hg 1249 (.add 1199 1248) (by decide +kernel)
  have h1248 := hg 1248 (.mul 951 971) (by decide +kernel)
  have h1199 := hg 1199 (.add 1159 1198) (by decide +kernel)
  have h1198 := hg 1198 (.mul 950 972) (by decide +kernel)
  have h1159 := hg 1159 (.add 1111 1158) (by decide +kernel)
  have h1158 := hg 1158 (.mul 949 973) (by decide +kernel)
  have h1111 := hg 1111 (.add 1069 1110) (by decide +kernel)
  have h1110 := hg 1110 (.mul 948 974) (by decide +kernel)
  have h1069 := hg 1069 (.add 1024 1068) (by decide +kernel)
  have h1068 := hg 1068 (.mul 947 975) (by decide +kernel)
  have h1024 := hg 1024 (.add 989 1023) (by decide +kernel)
  have h1023 := hg 1023 (.mul 27 976) (by decide +kernel)
  have h989 := hg 989 (.mul 946 977) (by decide +kernel)
  simp only [graphOpReal] at h1375 h1374 h1339 h1338 h1287 h1286 h1249 h1248 h1199 h1198 h1159 h1158 h1111 h1110 h1069 h1068 h1024 h1023 h989
  simp only [h1375,h1374,h1339,h1338,h1287,h1286,h1249,h1248,h1199,h1198,h1159,h1158,h1111,h1110,h1069,h1068,h1024,h1023,h989]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitF,sevenCubeLitG,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeFGRow10 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitFG[10]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=25) sevenCubeLitF v) (sevenLiteralVec (n:=21) sevenCubeLitG v) (10:ℕ) := by
  change v 1473 = _
  have h1473 := hg 1473 (.add 1431 1472) (by decide +kernel)
  have h1472 := hg 1472 (.mul 37 1470) (by decide +kernel)
  have h1470 := hg 1470 (.mul 33 930) (by decide +kernel)
  have h1431 := hg 1431 (.add 1385 1430) (by decide +kernel)
  have h1430 := hg 1430 (.mul 955 969) (by decide +kernel)
  have h1385 := hg 1385 (.add 1377 1384) (by decide +kernel)
  have h1384 := hg 1384 (.mul 37 1382) (by decide +kernel)
  have h1382 := hg 1382 (.mul 954 971) (by decide +kernel)
  have h1377 := hg 1377 (.add 1341 1376) (by decide +kernel)
  have h1376 := hg 1376 (.mul 33 954) (by decide +kernel)
  have h1341 := hg 1341 (.add 1297 1340) (by decide +kernel)
  have h1340 := hg 1340 (.mul 953 970) (by decide +kernel)
  have h1297 := hg 1297 (.add 1289 1296) (by decide +kernel)
  have h1296 := hg 1296 (.mul 37 1294) (by decide +kernel)
  have h1294 := hg 1294 (.mul 952 973) (by decide +kernel)
  have h1289 := hg 1289 (.add 1251 1288) (by decide +kernel)
  have h1288 := hg 1288 (.mul 952 971) (by decide +kernel)
  have h1251 := hg 1251 (.add 1209 1250) (by decide +kernel)
  have h1250 := hg 1250 (.mul 951 972) (by decide +kernel)
  have h1209 := hg 1209 (.add 1201 1208) (by decide +kernel)
  have h1208 := hg 1208 (.mul 37 1206) (by decide +kernel)
  have h1206 := hg 1206 (.mul 950 975) (by decide +kernel)
  have h1201 := hg 1201 (.add 1161 1200) (by decide +kernel)
  have h1200 := hg 1200 (.mul 950 973) (by decide +kernel)
  have h1161 := hg 1161 (.add 1121 1160) (by decide +kernel)
  have h1160 := hg 1160 (.mul 949 974) (by decide +kernel)
  have h1121 := hg 1121 (.add 1113 1120) (by decide +kernel)
  have h1120 := hg 1120 (.mul 37 1118) (by decide +kernel)
  have h1118 := hg 1118 (.mul 948 977) (by decide +kernel)
  have h1113 := hg 1113 (.add 1071 1112) (by decide +kernel)
  have h1112 := hg 1112 (.mul 948 975) (by decide +kernel)
  have h1071 := hg 1071 (.add 1034 1070) (by decide +kernel)
  have h1070 := hg 1070 (.mul 947 976) (by decide +kernel)
  have h1034 := hg 1034 (.add 1026 1033) (by decide +kernel)
  have h1033 := hg 1033 (.mul 37 1031) (by decide +kernel)
  have h1031 := hg 1031 (.mul 27 888) (by decide +kernel)
  have h1026 := hg 1026 (.add 990 1025) (by decide +kernel)
  have h1025 := hg 1025 (.mul 27 977) (by decide +kernel)
  have h990 := hg 990 (.mul 946 978) (by decide +kernel)
  simp only [graphOpReal] at h1473 h1472 h1470 h1431 h1430 h1385 h1384 h1382 h1377 h1376 h1341 h1340 h1297 h1296 h1294 h1289 h1288 h1251 h1250 h1209 h1208 h1206 h1201 h1200 h1161 h1160 h1121 h1120 h1118 h1113 h1112 h1071 h1070 h1034 h1033 h1031 h1026 h1025 h990
  simp only [h1473,h1472,h1470,h1431,h1430,h1385,h1384,h1382,h1377,h1376,h1341,h1340,h1297,h1296,h1294,h1289,h1288,h1251,h1250,h1209,h1208,h1206,h1201,h1200,h1161,h1160,h1121,h1120,h1118,h1113,h1112,h1071,h1070,h1034,h1033,h1031,h1026,h1025,h990]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitF,sevenCubeLitG,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

end
end ChapterSixVolume
end

-- SevenDirectCubeFGMergedPart01.lean
section
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

theorem sevenCubeFGRow11 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitFG[11]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=25) sevenCubeLitF v) (sevenLiteralVec (n:=21) sevenCubeLitG v) (11:ℕ) := by
  change v 1469 = _
  have h1469 := hg 1469 (.add 1433 1468) (by decide +kernel)
  have h1468 := hg 1468 (.mul 930 969) (by decide +kernel)
  have h1433 := hg 1433 (.add 1381 1432) (by decide +kernel)
  have h1432 := hg 1432 (.mul 33 955) (by decide +kernel)
  have h1381 := hg 1381 (.add 1343 1380) (by decide +kernel)
  have h1380 := hg 1380 (.mul 954 970) (by decide +kernel)
  have h1343 := hg 1343 (.add 1293 1342) (by decide +kernel)
  have h1342 := hg 1342 (.mul 953 971) (by decide +kernel)
  have h1293 := hg 1293 (.add 1253 1292) (by decide +kernel)
  have h1292 := hg 1292 (.mul 952 972) (by decide +kernel)
  have h1253 := hg 1253 (.add 1205 1252) (by decide +kernel)
  have h1252 := hg 1252 (.mul 951 973) (by decide +kernel)
  have h1205 := hg 1205 (.add 1163 1204) (by decide +kernel)
  have h1204 := hg 1204 (.mul 950 974) (by decide +kernel)
  have h1163 := hg 1163 (.add 1117 1162) (by decide +kernel)
  have h1162 := hg 1162 (.mul 949 975) (by decide +kernel)
  have h1117 := hg 1117 (.add 1073 1116) (by decide +kernel)
  have h1116 := hg 1116 (.mul 948 976) (by decide +kernel)
  have h1073 := hg 1073 (.add 1030 1072) (by decide +kernel)
  have h1072 := hg 1072 (.mul 947 977) (by decide +kernel)
  have h1030 := hg 1030 (.add 991 1029) (by decide +kernel)
  have h1029 := hg 1029 (.mul 27 978) (by decide +kernel)
  have h991 := hg 991 (.mul 888 946) (by decide +kernel)
  simp only [graphOpReal] at h1469 h1468 h1433 h1432 h1381 h1380 h1343 h1342 h1293 h1292 h1253 h1252 h1205 h1204 h1163 h1162 h1117 h1116 h1073 h1072 h1030 h1029 h991
  simp only [h1469,h1468,h1433,h1432,h1381,h1380,h1343,h1342,h1293,h1292,h1253,h1252,h1205,h1204,h1163,h1162,h1117,h1116,h1073,h1072,h1030,h1029,h991]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitF,sevenCubeLitG,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeFGRow12 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitFG[12]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=25) sevenCubeLitF v) (sevenLiteralVec (n:=21) sevenCubeLitG v) (12:ℕ) := by
  change v 1567 = _
  have h1567 := hg 1567 (.add 1525 1566) (by decide +kernel)
  have h1566 := hg 1566 (.mul 37 1564) (by decide +kernel)
  have h1564 := hg 1564 (.mul 33 934) (by decide +kernel)
  have h1525 := hg 1525 (.add 1479 1524) (by decide +kernel)
  have h1524 := hg 1524 (.mul 956 969) (by decide +kernel)
  have h1479 := hg 1479 (.add 1471 1478) (by decide +kernel)
  have h1478 := hg 1478 (.mul 37 1476) (by decide +kernel)
  have h1476 := hg 1476 (.mul 930 971) (by decide +kernel)
  have h1471 := hg 1471 (.add 1435 1470) (by decide +kernel)
  have h1470 := hg 1470 (.mul 33 930) (by decide +kernel)
  have h1435 := hg 1435 (.add 1391 1434) (by decide +kernel)
  have h1434 := hg 1434 (.mul 955 970) (by decide +kernel)
  have h1391 := hg 1391 (.add 1383 1390) (by decide +kernel)
  have h1390 := hg 1390 (.mul 37 1388) (by decide +kernel)
  have h1388 := hg 1388 (.mul 954 973) (by decide +kernel)
  have h1383 := hg 1383 (.add 1345 1382) (by decide +kernel)
  have h1382 := hg 1382 (.mul 954 971) (by decide +kernel)
  have h1345 := hg 1345 (.add 1303 1344) (by decide +kernel)
  have h1344 := hg 1344 (.mul 953 972) (by decide +kernel)
  have h1303 := hg 1303 (.add 1295 1302) (by decide +kernel)
  have h1302 := hg 1302 (.mul 37 1300) (by decide +kernel)
  have h1300 := hg 1300 (.mul 952 975) (by decide +kernel)
  have h1295 := hg 1295 (.add 1255 1294) (by decide +kernel)
  have h1294 := hg 1294 (.mul 952 973) (by decide +kernel)
  have h1255 := hg 1255 (.add 1215 1254) (by decide +kernel)
  have h1254 := hg 1254 (.mul 951 974) (by decide +kernel)
  have h1215 := hg 1215 (.add 1207 1214) (by decide +kernel)
  have h1214 := hg 1214 (.mul 37 1212) (by decide +kernel)
  have h1212 := hg 1212 (.mul 950 977) (by decide +kernel)
  have h1207 := hg 1207 (.add 1165 1206) (by decide +kernel)
  have h1206 := hg 1206 (.mul 950 975) (by decide +kernel)
  have h1165 := hg 1165 (.add 1127 1164) (by decide +kernel)
  have h1164 := hg 1164 (.mul 949 976) (by decide +kernel)
  have h1127 := hg 1127 (.add 1119 1126) (by decide +kernel)
  have h1126 := hg 1126 (.mul 37 1124) (by decide +kernel)
  have h1124 := hg 1124 (.mul 888 948) (by decide +kernel)
  have h1119 := hg 1119 (.add 1075 1118) (by decide +kernel)
  have h1118 := hg 1118 (.mul 948 977) (by decide +kernel)
  have h1075 := hg 1075 (.add 1040 1074) (by decide +kernel)
  have h1074 := hg 1074 (.mul 947 978) (by decide +kernel)
  have h1040 := hg 1040 (.add 1032 1039) (by decide +kernel)
  have h1039 := hg 1039 (.mul 37 1037) (by decide +kernel)
  have h1037 := hg 1037 (.mul 27 892) (by decide +kernel)
  have h1032 := hg 1032 (.add 992 1031) (by decide +kernel)
  have h1031 := hg 1031 (.mul 27 888) (by decide +kernel)
  have h992 := hg 992 (.mul 946 979) (by decide +kernel)
  simp only [graphOpReal] at h1567 h1566 h1564 h1525 h1524 h1479 h1478 h1476 h1471 h1470 h1435 h1434 h1391 h1390 h1388 h1383 h1382 h1345 h1344 h1303 h1302 h1300 h1295 h1294 h1255 h1254 h1215 h1214 h1212 h1207 h1206 h1165 h1164 h1127 h1126 h1124 h1119 h1118 h1075 h1074 h1040 h1039 h1037 h1032 h1031 h992
  simp only [h1567,h1566,h1564,h1525,h1524,h1479,h1478,h1476,h1471,h1470,h1435,h1434,h1391,h1390,h1388,h1383,h1382,h1345,h1344,h1303,h1302,h1300,h1295,h1294,h1255,h1254,h1215,h1214,h1212,h1207,h1206,h1165,h1164,h1127,h1126,h1124,h1119,h1118,h1075,h1074,h1040,h1039,h1037,h1032,h1031,h992]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitF,sevenCubeLitG,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeFGRow13 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitFG[13]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=25) sevenCubeLitF v) (sevenLiteralVec (n:=21) sevenCubeLitG v) (13:ℕ) := by
  change v 1563 = _
  have h1563 := hg 1563 (.add 1527 1562) (by decide +kernel)
  have h1562 := hg 1562 (.mul 934 969) (by decide +kernel)
  have h1527 := hg 1527 (.add 1475 1526) (by decide +kernel)
  have h1526 := hg 1526 (.mul 33 956) (by decide +kernel)
  have h1475 := hg 1475 (.add 1437 1474) (by decide +kernel)
  have h1474 := hg 1474 (.mul 930 970) (by decide +kernel)
  have h1437 := hg 1437 (.add 1387 1436) (by decide +kernel)
  have h1436 := hg 1436 (.mul 955 971) (by decide +kernel)
  have h1387 := hg 1387 (.add 1347 1386) (by decide +kernel)
  have h1386 := hg 1386 (.mul 954 972) (by decide +kernel)
  have h1347 := hg 1347 (.add 1299 1346) (by decide +kernel)
  have h1346 := hg 1346 (.mul 953 973) (by decide +kernel)
  have h1299 := hg 1299 (.add 1257 1298) (by decide +kernel)
  have h1298 := hg 1298 (.mul 952 974) (by decide +kernel)
  have h1257 := hg 1257 (.add 1211 1256) (by decide +kernel)
  have h1256 := hg 1256 (.mul 951 975) (by decide +kernel)
  have h1211 := hg 1211 (.add 1167 1210) (by decide +kernel)
  have h1210 := hg 1210 (.mul 950 976) (by decide +kernel)
  have h1167 := hg 1167 (.add 1123 1166) (by decide +kernel)
  have h1166 := hg 1166 (.mul 949 977) (by decide +kernel)
  have h1123 := hg 1123 (.add 1077 1122) (by decide +kernel)
  have h1122 := hg 1122 (.mul 948 978) (by decide +kernel)
  have h1077 := hg 1077 (.add 1036 1076) (by decide +kernel)
  have h1076 := hg 1076 (.mul 888 947) (by decide +kernel)
  have h1036 := hg 1036 (.add 993 1035) (by decide +kernel)
  have h1035 := hg 1035 (.mul 27 979) (by decide +kernel)
  have h993 := hg 993 (.mul 892 946) (by decide +kernel)
  simp only [graphOpReal] at h1563 h1562 h1527 h1526 h1475 h1474 h1437 h1436 h1387 h1386 h1347 h1346 h1299 h1298 h1257 h1256 h1211 h1210 h1167 h1166 h1123 h1122 h1077 h1076 h1036 h1035 h993
  simp only [h1563,h1562,h1527,h1526,h1475,h1474,h1437,h1436,h1387,h1386,h1347,h1346,h1299,h1298,h1257,h1256,h1211,h1210,h1167,h1166,h1123,h1122,h1077,h1076,h1036,h1035,h993]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitF,sevenCubeLitG,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeFGRow14 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitFG[14]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=25) sevenCubeLitF v) (sevenLiteralVec (n:=21) sevenCubeLitG v) (14:ℕ) := by
  change v 1661 = _
  have h1661 := hg 1661 (.add 1619 1660) (by decide +kernel)
  have h1660 := hg 1660 (.mul 37 1658) (by decide +kernel)
  have h1658 := hg 1658 (.mul 33 938) (by decide +kernel)
  have h1619 := hg 1619 (.add 1573 1618) (by decide +kernel)
  have h1618 := hg 1618 (.mul 936 969) (by decide +kernel)
  have h1573 := hg 1573 (.add 1565 1572) (by decide +kernel)
  have h1572 := hg 1572 (.mul 37 1570) (by decide +kernel)
  have h1570 := hg 1570 (.mul 934 971) (by decide +kernel)
  have h1565 := hg 1565 (.add 1529 1564) (by decide +kernel)
  have h1564 := hg 1564 (.mul 33 934) (by decide +kernel)
  have h1529 := hg 1529 (.add 1485 1528) (by decide +kernel)
  have h1528 := hg 1528 (.mul 956 970) (by decide +kernel)
  have h1485 := hg 1485 (.add 1477 1484) (by decide +kernel)
  have h1484 := hg 1484 (.mul 37 1482) (by decide +kernel)
  have h1482 := hg 1482 (.mul 930 973) (by decide +kernel)
  have h1477 := hg 1477 (.add 1439 1476) (by decide +kernel)
  have h1476 := hg 1476 (.mul 930 971) (by decide +kernel)
  have h1439 := hg 1439 (.add 1397 1438) (by decide +kernel)
  have h1438 := hg 1438 (.mul 955 972) (by decide +kernel)
  have h1397 := hg 1397 (.add 1389 1396) (by decide +kernel)
  have h1396 := hg 1396 (.mul 37 1394) (by decide +kernel)
  have h1394 := hg 1394 (.mul 954 975) (by decide +kernel)
  have h1389 := hg 1389 (.add 1349 1388) (by decide +kernel)
  have h1388 := hg 1388 (.mul 954 973) (by decide +kernel)
  have h1349 := hg 1349 (.add 1309 1348) (by decide +kernel)
  have h1348 := hg 1348 (.mul 953 974) (by decide +kernel)
  have h1309 := hg 1309 (.add 1301 1308) (by decide +kernel)
  have h1308 := hg 1308 (.mul 37 1306) (by decide +kernel)
  have h1306 := hg 1306 (.mul 952 977) (by decide +kernel)
  have h1301 := hg 1301 (.add 1259 1300) (by decide +kernel)
  have h1300 := hg 1300 (.mul 952 975) (by decide +kernel)
  have h1259 := hg 1259 (.add 1221 1258) (by decide +kernel)
  have h1258 := hg 1258 (.mul 951 976) (by decide +kernel)
  have h1221 := hg 1221 (.add 1213 1220) (by decide +kernel)
  have h1220 := hg 1220 (.mul 37 1218) (by decide +kernel)
  have h1218 := hg 1218 (.mul 888 950) (by decide +kernel)
  have h1213 := hg 1213 (.add 1169 1212) (by decide +kernel)
  have h1212 := hg 1212 (.mul 950 977) (by decide +kernel)
  have h1169 := hg 1169 (.add 1133 1168) (by decide +kernel)
  have h1168 := hg 1168 (.mul 949 978) (by decide +kernel)
  have h1133 := hg 1133 (.add 1125 1132) (by decide +kernel)
  have h1132 := hg 1132 (.mul 37 1130) (by decide +kernel)
  have h1130 := hg 1130 (.mul 892 948) (by decide +kernel)
  have h1125 := hg 1125 (.add 1079 1124) (by decide +kernel)
  have h1124 := hg 1124 (.mul 888 948) (by decide +kernel)
  have h1079 := hg 1079 (.add 1046 1078) (by decide +kernel)
  have h1078 := hg 1078 (.mul 947 979) (by decide +kernel)
  have h1046 := hg 1046 (.add 1038 1045) (by decide +kernel)
  have h1045 := hg 1045 (.mul 37 1043) (by decide +kernel)
  have h1043 := hg 1043 (.mul 27 762) (by decide +kernel)
  have h1038 := hg 1038 (.add 994 1037) (by decide +kernel)
  have h1037 := hg 1037 (.mul 27 892) (by decide +kernel)
  have h994 := hg 994 (.mul 894 946) (by decide +kernel)
  simp only [graphOpReal] at h1661 h1660 h1658 h1619 h1618 h1573 h1572 h1570 h1565 h1564 h1529 h1528 h1485 h1484 h1482 h1477 h1476 h1439 h1438 h1397 h1396 h1394 h1389 h1388 h1349 h1348 h1309 h1308 h1306 h1301 h1300 h1259 h1258 h1221 h1220 h1218 h1213 h1212 h1169 h1168 h1133 h1132 h1130 h1125 h1124 h1079 h1078 h1046 h1045 h1043 h1038 h1037 h994
  simp only [h1661,h1660,h1658,h1619,h1618,h1573,h1572,h1570,h1565,h1564,h1529,h1528,h1485,h1484,h1482,h1477,h1476,h1439,h1438,h1397,h1396,h1394,h1389,h1388,h1349,h1348,h1309,h1308,h1306,h1301,h1300,h1259,h1258,h1221,h1220,h1218,h1213,h1212,h1169,h1168,h1133,h1132,h1130,h1125,h1124,h1079,h1078,h1046,h1045,h1043,h1038,h1037,h994]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitF,sevenCubeLitG,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeFGRow15 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitFG[15]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=25) sevenCubeLitF v) (sevenLiteralVec (n:=21) sevenCubeLitG v) (15:ℕ) := by
  change v 1657 = _
  have h1657 := hg 1657 (.add 1621 1656) (by decide +kernel)
  have h1656 := hg 1656 (.mul 938 969) (by decide +kernel)
  have h1621 := hg 1621 (.add 1569 1620) (by decide +kernel)
  have h1620 := hg 1620 (.mul 33 936) (by decide +kernel)
  have h1569 := hg 1569 (.add 1531 1568) (by decide +kernel)
  have h1568 := hg 1568 (.mul 934 970) (by decide +kernel)
  have h1531 := hg 1531 (.add 1481 1530) (by decide +kernel)
  have h1530 := hg 1530 (.mul 956 971) (by decide +kernel)
  have h1481 := hg 1481 (.add 1441 1480) (by decide +kernel)
  have h1480 := hg 1480 (.mul 930 972) (by decide +kernel)
  have h1441 := hg 1441 (.add 1393 1440) (by decide +kernel)
  have h1440 := hg 1440 (.mul 955 973) (by decide +kernel)
  have h1393 := hg 1393 (.add 1351 1392) (by decide +kernel)
  have h1392 := hg 1392 (.mul 954 974) (by decide +kernel)
  have h1351 := hg 1351 (.add 1305 1350) (by decide +kernel)
  have h1350 := hg 1350 (.mul 953 975) (by decide +kernel)
  have h1305 := hg 1305 (.add 1261 1304) (by decide +kernel)
  have h1304 := hg 1304 (.mul 952 976) (by decide +kernel)
  have h1261 := hg 1261 (.add 1217 1260) (by decide +kernel)
  have h1260 := hg 1260 (.mul 951 977) (by decide +kernel)
  have h1217 := hg 1217 (.add 1171 1216) (by decide +kernel)
  have h1216 := hg 1216 (.mul 950 978) (by decide +kernel)
  have h1171 := hg 1171 (.add 1129 1170) (by decide +kernel)
  have h1170 := hg 1170 (.mul 888 949) (by decide +kernel)
  have h1129 := hg 1129 (.add 1081 1128) (by decide +kernel)
  have h1128 := hg 1128 (.mul 948 979) (by decide +kernel)
  have h1081 := hg 1081 (.add 1042 1080) (by decide +kernel)
  have h1080 := hg 1080 (.mul 892 947) (by decide +kernel)
  have h1042 := hg 1042 (.add 995 1041) (by decide +kernel)
  have h1041 := hg 1041 (.mul 27 894) (by decide +kernel)
  have h995 := hg 995 (.mul 762 946) (by decide +kernel)
  simp only [graphOpReal] at h1657 h1656 h1621 h1620 h1569 h1568 h1531 h1530 h1481 h1480 h1441 h1440 h1393 h1392 h1351 h1350 h1305 h1304 h1261 h1260 h1217 h1216 h1171 h1170 h1129 h1128 h1081 h1080 h1042 h1041 h995
  simp only [h1657,h1656,h1621,h1620,h1569,h1568,h1531,h1530,h1481,h1480,h1441,h1440,h1393,h1392,h1351,h1350,h1305,h1304,h1261,h1260,h1217,h1216,h1171,h1170,h1129,h1128,h1081,h1080,h1042,h1041,h995]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitF,sevenCubeLitG,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

end
end ChapterSixVolume
end

-- SevenDirectCubeFGMergedPart02.lean
section
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

theorem sevenCubeFGRow16 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitFG[16]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=25) sevenCubeLitF v) (sevenLiteralVec (n:=21) sevenCubeLitG v) (16:ℕ) := by
  change v 1755 = _
  have h1755 := hg 1755 (.add 1713 1754) (by decide +kernel)
  have h1754 := hg 1754 (.mul 37 1752) (by decide +kernel)
  have h1752 := hg 1752 (.mul 33 942) (by decide +kernel)
  have h1713 := hg 1713 (.add 1667 1712) (by decide +kernel)
  have h1712 := hg 1712 (.mul 940 969) (by decide +kernel)
  have h1667 := hg 1667 (.add 1659 1666) (by decide +kernel)
  have h1666 := hg 1666 (.mul 37 1664) (by decide +kernel)
  have h1664 := hg 1664 (.mul 938 971) (by decide +kernel)
  have h1659 := hg 1659 (.add 1623 1658) (by decide +kernel)
  have h1658 := hg 1658 (.mul 33 938) (by decide +kernel)
  have h1623 := hg 1623 (.add 1579 1622) (by decide +kernel)
  have h1622 := hg 1622 (.mul 936 970) (by decide +kernel)
  have h1579 := hg 1579 (.add 1571 1578) (by decide +kernel)
  have h1578 := hg 1578 (.mul 37 1576) (by decide +kernel)
  have h1576 := hg 1576 (.mul 934 973) (by decide +kernel)
  have h1571 := hg 1571 (.add 1533 1570) (by decide +kernel)
  have h1570 := hg 1570 (.mul 934 971) (by decide +kernel)
  have h1533 := hg 1533 (.add 1491 1532) (by decide +kernel)
  have h1532 := hg 1532 (.mul 956 972) (by decide +kernel)
  have h1491 := hg 1491 (.add 1483 1490) (by decide +kernel)
  have h1490 := hg 1490 (.mul 37 1488) (by decide +kernel)
  have h1488 := hg 1488 (.mul 930 975) (by decide +kernel)
  have h1483 := hg 1483 (.add 1443 1482) (by decide +kernel)
  have h1482 := hg 1482 (.mul 930 973) (by decide +kernel)
  have h1443 := hg 1443 (.add 1403 1442) (by decide +kernel)
  have h1442 := hg 1442 (.mul 955 974) (by decide +kernel)
  have h1403 := hg 1403 (.add 1395 1402) (by decide +kernel)
  have h1402 := hg 1402 (.mul 37 1400) (by decide +kernel)
  have h1400 := hg 1400 (.mul 954 977) (by decide +kernel)
  have h1395 := hg 1395 (.add 1353 1394) (by decide +kernel)
  have h1394 := hg 1394 (.mul 954 975) (by decide +kernel)
  have h1353 := hg 1353 (.add 1315 1352) (by decide +kernel)
  have h1352 := hg 1352 (.mul 953 976) (by decide +kernel)
  have h1315 := hg 1315 (.add 1307 1314) (by decide +kernel)
  have h1314 := hg 1314 (.mul 37 1312) (by decide +kernel)
  have h1312 := hg 1312 (.mul 888 952) (by decide +kernel)
  have h1307 := hg 1307 (.add 1263 1306) (by decide +kernel)
  have h1306 := hg 1306 (.mul 952 977) (by decide +kernel)
  have h1263 := hg 1263 (.add 1227 1262) (by decide +kernel)
  have h1262 := hg 1262 (.mul 951 978) (by decide +kernel)
  have h1227 := hg 1227 (.add 1219 1226) (by decide +kernel)
  have h1226 := hg 1226 (.mul 37 1224) (by decide +kernel)
  have h1224 := hg 1224 (.mul 892 950) (by decide +kernel)
  have h1219 := hg 1219 (.add 1173 1218) (by decide +kernel)
  have h1218 := hg 1218 (.mul 888 950) (by decide +kernel)
  have h1173 := hg 1173 (.add 1139 1172) (by decide +kernel)
  have h1172 := hg 1172 (.mul 949 979) (by decide +kernel)
  have h1139 := hg 1139 (.add 1131 1138) (by decide +kernel)
  have h1138 := hg 1138 (.mul 37 1136) (by decide +kernel)
  have h1136 := hg 1136 (.mul 762 948) (by decide +kernel)
  have h1131 := hg 1131 (.add 1083 1130) (by decide +kernel)
  have h1130 := hg 1130 (.mul 892 948) (by decide +kernel)
  have h1083 := hg 1083 (.add 1052 1082) (by decide +kernel)
  have h1082 := hg 1082 (.mul 894 947) (by decide +kernel)
  have h1052 := hg 1052 (.add 1044 1051) (by decide +kernel)
  have h1051 := hg 1051 (.mul 37 1049) (by decide +kernel)
  have h1049 := hg 1049 (.mul 27 764) (by decide +kernel)
  have h1044 := hg 1044 (.add 996 1043) (by decide +kernel)
  have h1043 := hg 1043 (.mul 27 762) (by decide +kernel)
  have h996 := hg 996 (.mul 896 946) (by decide +kernel)
  simp only [graphOpReal] at h1755 h1754 h1752 h1713 h1712 h1667 h1666 h1664 h1659 h1658 h1623 h1622 h1579 h1578 h1576 h1571 h1570 h1533 h1532 h1491 h1490 h1488 h1483 h1482 h1443 h1442 h1403 h1402 h1400 h1395 h1394 h1353 h1352 h1315 h1314 h1312 h1307 h1306 h1263 h1262 h1227 h1226 h1224 h1219 h1218 h1173 h1172 h1139 h1138 h1136 h1131 h1130 h1083 h1082 h1052 h1051 h1049 h1044 h1043 h996
  simp only [h1755,h1754,h1752,h1713,h1712,h1667,h1666,h1664,h1659,h1658,h1623,h1622,h1579,h1578,h1576,h1571,h1570,h1533,h1532,h1491,h1490,h1488,h1483,h1482,h1443,h1442,h1403,h1402,h1400,h1395,h1394,h1353,h1352,h1315,h1314,h1312,h1307,h1306,h1263,h1262,h1227,h1226,h1224,h1219,h1218,h1173,h1172,h1139,h1138,h1136,h1131,h1130,h1083,h1082,h1052,h1051,h1049,h1044,h1043,h996]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitF,sevenCubeLitG,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeFGRow17 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitFG[17]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=25) sevenCubeLitF v) (sevenLiteralVec (n:=21) sevenCubeLitG v) (17:ℕ) := by
  change v 1751 = _
  have h1751 := hg 1751 (.add 1715 1750) (by decide +kernel)
  have h1750 := hg 1750 (.mul 942 969) (by decide +kernel)
  have h1715 := hg 1715 (.add 1663 1714) (by decide +kernel)
  have h1714 := hg 1714 (.mul 33 940) (by decide +kernel)
  have h1663 := hg 1663 (.add 1625 1662) (by decide +kernel)
  have h1662 := hg 1662 (.mul 938 970) (by decide +kernel)
  have h1625 := hg 1625 (.add 1575 1624) (by decide +kernel)
  have h1624 := hg 1624 (.mul 936 971) (by decide +kernel)
  have h1575 := hg 1575 (.add 1535 1574) (by decide +kernel)
  have h1574 := hg 1574 (.mul 934 972) (by decide +kernel)
  have h1535 := hg 1535 (.add 1487 1534) (by decide +kernel)
  have h1534 := hg 1534 (.mul 956 973) (by decide +kernel)
  have h1487 := hg 1487 (.add 1445 1486) (by decide +kernel)
  have h1486 := hg 1486 (.mul 930 974) (by decide +kernel)
  have h1445 := hg 1445 (.add 1399 1444) (by decide +kernel)
  have h1444 := hg 1444 (.mul 955 975) (by decide +kernel)
  have h1399 := hg 1399 (.add 1355 1398) (by decide +kernel)
  have h1398 := hg 1398 (.mul 954 976) (by decide +kernel)
  have h1355 := hg 1355 (.add 1311 1354) (by decide +kernel)
  have h1354 := hg 1354 (.mul 953 977) (by decide +kernel)
  have h1311 := hg 1311 (.add 1265 1310) (by decide +kernel)
  have h1310 := hg 1310 (.mul 952 978) (by decide +kernel)
  have h1265 := hg 1265 (.add 1223 1264) (by decide +kernel)
  have h1264 := hg 1264 (.mul 888 951) (by decide +kernel)
  have h1223 := hg 1223 (.add 1175 1222) (by decide +kernel)
  have h1222 := hg 1222 (.mul 950 979) (by decide +kernel)
  have h1175 := hg 1175 (.add 1135 1174) (by decide +kernel)
  have h1174 := hg 1174 (.mul 892 949) (by decide +kernel)
  have h1135 := hg 1135 (.add 1085 1134) (by decide +kernel)
  have h1134 := hg 1134 (.mul 894 948) (by decide +kernel)
  have h1085 := hg 1085 (.add 1048 1084) (by decide +kernel)
  have h1084 := hg 1084 (.mul 762 947) (by decide +kernel)
  have h1048 := hg 1048 (.add 997 1047) (by decide +kernel)
  have h1047 := hg 1047 (.mul 27 896) (by decide +kernel)
  have h997 := hg 997 (.mul 764 946) (by decide +kernel)
  simp only [graphOpReal] at h1751 h1750 h1715 h1714 h1663 h1662 h1625 h1624 h1575 h1574 h1535 h1534 h1487 h1486 h1445 h1444 h1399 h1398 h1355 h1354 h1311 h1310 h1265 h1264 h1223 h1222 h1175 h1174 h1135 h1134 h1085 h1084 h1048 h1047 h997
  simp only [h1751,h1750,h1715,h1714,h1663,h1662,h1625,h1624,h1575,h1574,h1535,h1534,h1487,h1486,h1445,h1444,h1399,h1398,h1355,h1354,h1311,h1310,h1265,h1264,h1223,h1222,h1175,h1174,h1135,h1134,h1085,h1084,h1048,h1047,h997]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitF,sevenCubeLitG,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeFGRow18 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitFG[18]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=25) sevenCubeLitF v) (sevenLiteralVec (n:=21) sevenCubeLitG v) (18:ℕ) := by
  change v 1849 = _
  have h1849 := hg 1849 (.add 1807 1848) (by decide +kernel)
  have h1848 := hg 1848 (.mul 37 1846) (by decide +kernel)
  have h1846 := hg 1846 (.mul 33 302) (by decide +kernel)
  have h1807 := hg 1807 (.add 1761 1806) (by decide +kernel)
  have h1806 := hg 1806 (.mul 944 969) (by decide +kernel)
  have h1761 := hg 1761 (.add 1753 1760) (by decide +kernel)
  have h1760 := hg 1760 (.mul 37 1758) (by decide +kernel)
  have h1758 := hg 1758 (.mul 942 971) (by decide +kernel)
  have h1753 := hg 1753 (.add 1717 1752) (by decide +kernel)
  have h1752 := hg 1752 (.mul 33 942) (by decide +kernel)
  have h1717 := hg 1717 (.add 1673 1716) (by decide +kernel)
  have h1716 := hg 1716 (.mul 940 970) (by decide +kernel)
  have h1673 := hg 1673 (.add 1665 1672) (by decide +kernel)
  have h1672 := hg 1672 (.mul 37 1670) (by decide +kernel)
  have h1670 := hg 1670 (.mul 938 973) (by decide +kernel)
  have h1665 := hg 1665 (.add 1627 1664) (by decide +kernel)
  have h1664 := hg 1664 (.mul 938 971) (by decide +kernel)
  have h1627 := hg 1627 (.add 1585 1626) (by decide +kernel)
  have h1626 := hg 1626 (.mul 936 972) (by decide +kernel)
  have h1585 := hg 1585 (.add 1577 1584) (by decide +kernel)
  have h1584 := hg 1584 (.mul 37 1582) (by decide +kernel)
  have h1582 := hg 1582 (.mul 934 975) (by decide +kernel)
  have h1577 := hg 1577 (.add 1537 1576) (by decide +kernel)
  have h1576 := hg 1576 (.mul 934 973) (by decide +kernel)
  have h1537 := hg 1537 (.add 1497 1536) (by decide +kernel)
  have h1536 := hg 1536 (.mul 956 974) (by decide +kernel)
  have h1497 := hg 1497 (.add 1489 1496) (by decide +kernel)
  have h1496 := hg 1496 (.mul 37 1494) (by decide +kernel)
  have h1494 := hg 1494 (.mul 930 977) (by decide +kernel)
  have h1489 := hg 1489 (.add 1447 1488) (by decide +kernel)
  have h1488 := hg 1488 (.mul 930 975) (by decide +kernel)
  have h1447 := hg 1447 (.add 1409 1446) (by decide +kernel)
  have h1446 := hg 1446 (.mul 955 976) (by decide +kernel)
  have h1409 := hg 1409 (.add 1401 1408) (by decide +kernel)
  have h1408 := hg 1408 (.mul 37 1406) (by decide +kernel)
  have h1406 := hg 1406 (.mul 888 954) (by decide +kernel)
  have h1401 := hg 1401 (.add 1357 1400) (by decide +kernel)
  have h1400 := hg 1400 (.mul 954 977) (by decide +kernel)
  have h1357 := hg 1357 (.add 1321 1356) (by decide +kernel)
  have h1356 := hg 1356 (.mul 953 978) (by decide +kernel)
  have h1321 := hg 1321 (.add 1313 1320) (by decide +kernel)
  have h1320 := hg 1320 (.mul 37 1318) (by decide +kernel)
  have h1318 := hg 1318 (.mul 892 952) (by decide +kernel)
  have h1313 := hg 1313 (.add 1267 1312) (by decide +kernel)
  have h1312 := hg 1312 (.mul 888 952) (by decide +kernel)
  have h1267 := hg 1267 (.add 1233 1266) (by decide +kernel)
  have h1266 := hg 1266 (.mul 951 979) (by decide +kernel)
  have h1233 := hg 1233 (.add 1225 1232) (by decide +kernel)
  have h1232 := hg 1232 (.mul 37 1230) (by decide +kernel)
  have h1230 := hg 1230 (.mul 762 950) (by decide +kernel)
  have h1225 := hg 1225 (.add 1177 1224) (by decide +kernel)
  have h1224 := hg 1224 (.mul 892 950) (by decide +kernel)
  have h1177 := hg 1177 (.add 1145 1176) (by decide +kernel)
  have h1176 := hg 1176 (.mul 894 949) (by decide +kernel)
  have h1145 := hg 1145 (.add 1137 1144) (by decide +kernel)
  have h1144 := hg 1144 (.mul 37 1142) (by decide +kernel)
  have h1142 := hg 1142 (.mul 764 948) (by decide +kernel)
  have h1137 := hg 1137 (.add 1087 1136) (by decide +kernel)
  have h1136 := hg 1136 (.mul 762 948) (by decide +kernel)
  have h1087 := hg 1087 (.add 1050 1086) (by decide +kernel)
  have h1086 := hg 1086 (.mul 896 947) (by decide +kernel)
  have h1050 := hg 1050 (.add 998 1049) (by decide +kernel)
  have h1049 := hg 1049 (.mul 27 764) (by decide +kernel)
  have h998 := hg 998 (.mul 765 946) (by decide +kernel)
  simp only [graphOpReal] at h1849 h1848 h1846 h1807 h1806 h1761 h1760 h1758 h1753 h1752 h1717 h1716 h1673 h1672 h1670 h1665 h1664 h1627 h1626 h1585 h1584 h1582 h1577 h1576 h1537 h1536 h1497 h1496 h1494 h1489 h1488 h1447 h1446 h1409 h1408 h1406 h1401 h1400 h1357 h1356 h1321 h1320 h1318 h1313 h1312 h1267 h1266 h1233 h1232 h1230 h1225 h1224 h1177 h1176 h1145 h1144 h1142 h1137 h1136 h1087 h1086 h1050 h1049 h998
  simp only [h1849,h1848,h1846,h1807,h1806,h1761,h1760,h1758,h1753,h1752,h1717,h1716,h1673,h1672,h1670,h1665,h1664,h1627,h1626,h1585,h1584,h1582,h1577,h1576,h1537,h1536,h1497,h1496,h1494,h1489,h1488,h1447,h1446,h1409,h1408,h1406,h1401,h1400,h1357,h1356,h1321,h1320,h1318,h1313,h1312,h1267,h1266,h1233,h1232,h1230,h1225,h1224,h1177,h1176,h1145,h1144,h1142,h1137,h1136,h1087,h1086,h1050,h1049,h998]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitF,sevenCubeLitG,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeFGRow19 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitFG[19]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=25) sevenCubeLitF v) (sevenLiteralVec (n:=21) sevenCubeLitG v) (19:ℕ) := by
  change v 1845 = _
  have h1845 := hg 1845 (.add 1809 1844) (by decide +kernel)
  have h1844 := hg 1844 (.mul 302 969) (by decide +kernel)
  have h1809 := hg 1809 (.add 1757 1808) (by decide +kernel)
  have h1808 := hg 1808 (.mul 33 944) (by decide +kernel)
  have h1757 := hg 1757 (.add 1719 1756) (by decide +kernel)
  have h1756 := hg 1756 (.mul 942 970) (by decide +kernel)
  have h1719 := hg 1719 (.add 1669 1718) (by decide +kernel)
  have h1718 := hg 1718 (.mul 940 971) (by decide +kernel)
  have h1669 := hg 1669 (.add 1629 1668) (by decide +kernel)
  have h1668 := hg 1668 (.mul 938 972) (by decide +kernel)
  have h1629 := hg 1629 (.add 1581 1628) (by decide +kernel)
  have h1628 := hg 1628 (.mul 936 973) (by decide +kernel)
  have h1581 := hg 1581 (.add 1539 1580) (by decide +kernel)
  have h1580 := hg 1580 (.mul 934 974) (by decide +kernel)
  have h1539 := hg 1539 (.add 1493 1538) (by decide +kernel)
  have h1538 := hg 1538 (.mul 956 975) (by decide +kernel)
  have h1493 := hg 1493 (.add 1449 1492) (by decide +kernel)
  have h1492 := hg 1492 (.mul 930 976) (by decide +kernel)
  have h1449 := hg 1449 (.add 1405 1448) (by decide +kernel)
  have h1448 := hg 1448 (.mul 955 977) (by decide +kernel)
  have h1405 := hg 1405 (.add 1359 1404) (by decide +kernel)
  have h1404 := hg 1404 (.mul 954 978) (by decide +kernel)
  have h1359 := hg 1359 (.add 1317 1358) (by decide +kernel)
  have h1358 := hg 1358 (.mul 888 953) (by decide +kernel)
  have h1317 := hg 1317 (.add 1269 1316) (by decide +kernel)
  have h1316 := hg 1316 (.mul 952 979) (by decide +kernel)
  have h1269 := hg 1269 (.add 1229 1268) (by decide +kernel)
  have h1268 := hg 1268 (.mul 892 951) (by decide +kernel)
  have h1229 := hg 1229 (.add 1179 1228) (by decide +kernel)
  have h1228 := hg 1228 (.mul 894 950) (by decide +kernel)
  have h1179 := hg 1179 (.add 1141 1178) (by decide +kernel)
  have h1178 := hg 1178 (.mul 762 949) (by decide +kernel)
  have h1141 := hg 1141 (.add 1089 1140) (by decide +kernel)
  have h1140 := hg 1140 (.mul 896 948) (by decide +kernel)
  have h1089 := hg 1089 (.add 1053 1088) (by decide +kernel)
  have h1088 := hg 1088 (.mul 764 947) (by decide +kernel)
  have h1053 := hg 1053 (.mul 27 765) (by decide +kernel)
  simp only [graphOpReal] at h1845 h1844 h1809 h1808 h1757 h1756 h1719 h1718 h1669 h1668 h1629 h1628 h1581 h1580 h1539 h1538 h1493 h1492 h1449 h1448 h1405 h1404 h1359 h1358 h1317 h1316 h1269 h1268 h1229 h1228 h1179 h1178 h1141 h1140 h1089 h1088 h1053
  simp only [h1845,h1844,h1809,h1808,h1757,h1756,h1719,h1718,h1669,h1668,h1629,h1628,h1581,h1580,h1539,h1538,h1493,h1492,h1449,h1448,h1405,h1404,h1359,h1358,h1317,h1316,h1269,h1268,h1229,h1228,h1179,h1178,h1141,h1140,h1089,h1088,h1053]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitF,sevenCubeLitG,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

end
end ChapterSixVolume
end
