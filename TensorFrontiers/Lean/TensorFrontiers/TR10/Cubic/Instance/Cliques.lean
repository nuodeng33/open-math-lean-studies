module

public import TensorFrontiers.TR10.Cubic.Instance.Adjacency
public import TensorFrontiers.TR10.Cubic.Graph

/-! Each four-clique is a tetrahedron. No five-clique exists. -/

@[expose] public section
set_option autoImplicit false
namespace TensorFrontiers.TR10.Cubic.Instance

open Verify
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000


private theorem cliques_0_11 : block (Graph.cliqueCheck face adj search) 0 11 = true := by decide +kernel
private theorem cliques_11_11 : block (Graph.cliqueCheck face adj search) 11 11 = true := by decide +kernel
private theorem cliques_0_22 : block (Graph.cliqueCheck face adj search) 0 22 = true :=
  block_join (lo := 0) (a := 11) (b := 11) cliques_0_11 cliques_11_11
private theorem cliques_22_11 : block (Graph.cliqueCheck face adj search) 22 11 = true := by decide +kernel
private theorem cliques_33_11 : block (Graph.cliqueCheck face adj search) 33 11 = true := by decide +kernel
private theorem cliques_22_22 : block (Graph.cliqueCheck face adj search) 22 22 = true :=
  block_join (lo := 22) (a := 11) (b := 11) cliques_22_11 cliques_33_11
private theorem cliques_0_44 : block (Graph.cliqueCheck face adj search) 0 44 = true :=
  block_join (lo := 0) (a := 22) (b := 22) cliques_0_22 cliques_22_22
private theorem cliques_44_11 : block (Graph.cliqueCheck face adj search) 44 11 = true := by decide +kernel
private theorem cliques_55_11 : block (Graph.cliqueCheck face adj search) 55 11 = true := by decide +kernel
private theorem cliques_44_22 : block (Graph.cliqueCheck face adj search) 44 22 = true :=
  block_join (lo := 44) (a := 11) (b := 11) cliques_44_11 cliques_55_11
private theorem cliques_66_11 : block (Graph.cliqueCheck face adj search) 66 11 = true := by decide +kernel
private theorem cliques_77_12 : block (Graph.cliqueCheck face adj search) 77 12 = true := by decide +kernel
private theorem cliques_66_23 : block (Graph.cliqueCheck face adj search) 66 23 = true :=
  block_join (lo := 66) (a := 11) (b := 12) cliques_66_11 cliques_77_12
private theorem cliques_44_45 : block (Graph.cliqueCheck face adj search) 44 45 = true :=
  block_join (lo := 44) (a := 22) (b := 23) cliques_44_22 cliques_66_23
private theorem cliques_0_89 : block (Graph.cliqueCheck face adj search) 0 89 = true :=
  block_join (lo := 0) (a := 44) (b := 45) cliques_0_44 cliques_44_45
private theorem cliques_89_11 : block (Graph.cliqueCheck face adj search) 89 11 = true := by decide +kernel
private theorem cliques_100_11 : block (Graph.cliqueCheck face adj search) 100 11 = true := by decide +kernel
private theorem cliques_89_22 : block (Graph.cliqueCheck face adj search) 89 22 = true :=
  block_join (lo := 89) (a := 11) (b := 11) cliques_89_11 cliques_100_11
private theorem cliques_111_11 : block (Graph.cliqueCheck face adj search) 111 11 = true := by decide +kernel
private theorem cliques_122_11 : block (Graph.cliqueCheck face adj search) 122 11 = true := by decide +kernel
private theorem cliques_111_22 : block (Graph.cliqueCheck face adj search) 111 22 = true :=
  block_join (lo := 111) (a := 11) (b := 11) cliques_111_11 cliques_122_11
private theorem cliques_89_44 : block (Graph.cliqueCheck face adj search) 89 44 = true :=
  block_join (lo := 89) (a := 22) (b := 22) cliques_89_22 cliques_111_22
private theorem cliques_133_11 : block (Graph.cliqueCheck face adj search) 133 11 = true := by decide +kernel
private theorem cliques_144_11 : block (Graph.cliqueCheck face adj search) 144 11 = true := by decide +kernel
private theorem cliques_133_22 : block (Graph.cliqueCheck face adj search) 133 22 = true :=
  block_join (lo := 133) (a := 11) (b := 11) cliques_133_11 cliques_144_11
private theorem cliques_155_11 : block (Graph.cliqueCheck face adj search) 155 11 = true := by decide +kernel
private theorem cliques_166_12 : block (Graph.cliqueCheck face adj search) 166 12 = true := by decide +kernel
private theorem cliques_155_23 : block (Graph.cliqueCheck face adj search) 155 23 = true :=
  block_join (lo := 155) (a := 11) (b := 12) cliques_155_11 cliques_166_12
private theorem cliques_133_45 : block (Graph.cliqueCheck face adj search) 133 45 = true :=
  block_join (lo := 133) (a := 22) (b := 23) cliques_133_22 cliques_155_23
private theorem cliques_89_89 : block (Graph.cliqueCheck face adj search) 89 89 = true :=
  block_join (lo := 89) (a := 44) (b := 45) cliques_89_44 cliques_133_45
private theorem cliques_0_178 : block (Graph.cliqueCheck face adj search) 0 178 = true :=
  block_join (lo := 0) (a := 89) (b := 89) cliques_0_89 cliques_89_89
private theorem cliques_178_11 : block (Graph.cliqueCheck face adj search) 178 11 = true := by decide +kernel
private theorem cliques_189_11 : block (Graph.cliqueCheck face adj search) 189 11 = true := by decide +kernel
private theorem cliques_178_22 : block (Graph.cliqueCheck face adj search) 178 22 = true :=
  block_join (lo := 178) (a := 11) (b := 11) cliques_178_11 cliques_189_11
private theorem cliques_200_11 : block (Graph.cliqueCheck face adj search) 200 11 = true := by decide +kernel
private theorem cliques_211_11 : block (Graph.cliqueCheck face adj search) 211 11 = true := by decide +kernel
private theorem cliques_200_22 : block (Graph.cliqueCheck face adj search) 200 22 = true :=
  block_join (lo := 200) (a := 11) (b := 11) cliques_200_11 cliques_211_11
private theorem cliques_178_44 : block (Graph.cliqueCheck face adj search) 178 44 = true :=
  block_join (lo := 178) (a := 22) (b := 22) cliques_178_22 cliques_200_22
private theorem cliques_222_11 : block (Graph.cliqueCheck face adj search) 222 11 = true := by decide +kernel
private theorem cliques_233_11 : block (Graph.cliqueCheck face adj search) 233 11 = true := by decide +kernel
private theorem cliques_222_22 : block (Graph.cliqueCheck face adj search) 222 22 = true :=
  block_join (lo := 222) (a := 11) (b := 11) cliques_222_11 cliques_233_11
private theorem cliques_244_11 : block (Graph.cliqueCheck face adj search) 244 11 = true := by decide +kernel
private theorem cliques_255_12 : block (Graph.cliqueCheck face adj search) 255 12 = true := by decide +kernel
private theorem cliques_244_23 : block (Graph.cliqueCheck face adj search) 244 23 = true :=
  block_join (lo := 244) (a := 11) (b := 12) cliques_244_11 cliques_255_12
private theorem cliques_222_45 : block (Graph.cliqueCheck face adj search) 222 45 = true :=
  block_join (lo := 222) (a := 22) (b := 23) cliques_222_22 cliques_244_23
private theorem cliques_178_89 : block (Graph.cliqueCheck face adj search) 178 89 = true :=
  block_join (lo := 178) (a := 44) (b := 45) cliques_178_44 cliques_222_45
private theorem cliques_267_11 : block (Graph.cliqueCheck face adj search) 267 11 = true := by decide +kernel
private theorem cliques_278_11 : block (Graph.cliqueCheck face adj search) 278 11 = true := by decide +kernel
private theorem cliques_267_22 : block (Graph.cliqueCheck face adj search) 267 22 = true :=
  block_join (lo := 267) (a := 11) (b := 11) cliques_267_11 cliques_278_11
private theorem cliques_289_11 : block (Graph.cliqueCheck face adj search) 289 11 = true := by decide +kernel
private theorem cliques_300_12 : block (Graph.cliqueCheck face adj search) 300 12 = true := by decide +kernel
private theorem cliques_289_23 : block (Graph.cliqueCheck face adj search) 289 23 = true :=
  block_join (lo := 289) (a := 11) (b := 12) cliques_289_11 cliques_300_12
private theorem cliques_267_45 : block (Graph.cliqueCheck face adj search) 267 45 = true :=
  block_join (lo := 267) (a := 22) (b := 23) cliques_267_22 cliques_289_23
private theorem cliques_312_11 : block (Graph.cliqueCheck face adj search) 312 11 = true := by decide +kernel
private theorem cliques_323_11 : block (Graph.cliqueCheck face adj search) 323 11 = true := by decide +kernel
private theorem cliques_312_22 : block (Graph.cliqueCheck face adj search) 312 22 = true :=
  block_join (lo := 312) (a := 11) (b := 11) cliques_312_11 cliques_323_11
private theorem cliques_334_11 : block (Graph.cliqueCheck face adj search) 334 11 = true := by decide +kernel
private theorem cliques_345_12 : block (Graph.cliqueCheck face adj search) 345 12 = true := by decide +kernel
private theorem cliques_334_23 : block (Graph.cliqueCheck face adj search) 334 23 = true :=
  block_join (lo := 334) (a := 11) (b := 12) cliques_334_11 cliques_345_12
private theorem cliques_312_45 : block (Graph.cliqueCheck face adj search) 312 45 = true :=
  block_join (lo := 312) (a := 22) (b := 23) cliques_312_22 cliques_334_23
private theorem cliques_267_90 : block (Graph.cliqueCheck face adj search) 267 90 = true :=
  block_join (lo := 267) (a := 45) (b := 45) cliques_267_45 cliques_312_45
private theorem cliques_178_179 : block (Graph.cliqueCheck face adj search) 178 179 = true :=
  block_join (lo := 178) (a := 89) (b := 90) cliques_178_89 cliques_267_90
private theorem cliques_0_357 : block (Graph.cliqueCheck face adj search) 0 357 = true :=
  block_join (lo := 0) (a := 178) (b := 179) cliques_0_178 cliques_178_179
private theorem cliques_357_11 : block (Graph.cliqueCheck face adj search) 357 11 = true := by decide +kernel
private theorem cliques_368_11 : block (Graph.cliqueCheck face adj search) 368 11 = true := by decide +kernel
private theorem cliques_357_22 : block (Graph.cliqueCheck face adj search) 357 22 = true :=
  block_join (lo := 357) (a := 11) (b := 11) cliques_357_11 cliques_368_11
private theorem cliques_379_11 : block (Graph.cliqueCheck face adj search) 379 11 = true := by decide +kernel
private theorem cliques_390_11 : block (Graph.cliqueCheck face adj search) 390 11 = true := by decide +kernel
private theorem cliques_379_22 : block (Graph.cliqueCheck face adj search) 379 22 = true :=
  block_join (lo := 379) (a := 11) (b := 11) cliques_379_11 cliques_390_11
private theorem cliques_357_44 : block (Graph.cliqueCheck face adj search) 357 44 = true :=
  block_join (lo := 357) (a := 22) (b := 22) cliques_357_22 cliques_379_22
private theorem cliques_401_11 : block (Graph.cliqueCheck face adj search) 401 11 = true := by decide +kernel
private theorem cliques_412_11 : block (Graph.cliqueCheck face adj search) 412 11 = true := by decide +kernel
private theorem cliques_401_22 : block (Graph.cliqueCheck face adj search) 401 22 = true :=
  block_join (lo := 401) (a := 11) (b := 11) cliques_401_11 cliques_412_11
private theorem cliques_423_11 : block (Graph.cliqueCheck face adj search) 423 11 = true := by decide +kernel
private theorem cliques_434_12 : block (Graph.cliqueCheck face adj search) 434 12 = true := by decide +kernel
private theorem cliques_423_23 : block (Graph.cliqueCheck face adj search) 423 23 = true :=
  block_join (lo := 423) (a := 11) (b := 12) cliques_423_11 cliques_434_12
private theorem cliques_401_45 : block (Graph.cliqueCheck face adj search) 401 45 = true :=
  block_join (lo := 401) (a := 22) (b := 23) cliques_401_22 cliques_423_23
private theorem cliques_357_89 : block (Graph.cliqueCheck face adj search) 357 89 = true :=
  block_join (lo := 357) (a := 44) (b := 45) cliques_357_44 cliques_401_45
private theorem cliques_446_11 : block (Graph.cliqueCheck face adj search) 446 11 = true := by decide +kernel
private theorem cliques_457_11 : block (Graph.cliqueCheck face adj search) 457 11 = true := by decide +kernel
private theorem cliques_446_22 : block (Graph.cliqueCheck face adj search) 446 22 = true :=
  block_join (lo := 446) (a := 11) (b := 11) cliques_446_11 cliques_457_11
private theorem cliques_468_11 : block (Graph.cliqueCheck face adj search) 468 11 = true := by decide +kernel
private theorem cliques_479_11 : block (Graph.cliqueCheck face adj search) 479 11 = true := by decide +kernel
private theorem cliques_468_22 : block (Graph.cliqueCheck face adj search) 468 22 = true :=
  block_join (lo := 468) (a := 11) (b := 11) cliques_468_11 cliques_479_11
private theorem cliques_446_44 : block (Graph.cliqueCheck face adj search) 446 44 = true :=
  block_join (lo := 446) (a := 22) (b := 22) cliques_446_22 cliques_468_22
private theorem cliques_490_11 : block (Graph.cliqueCheck face adj search) 490 11 = true := by decide +kernel
private theorem cliques_501_11 : block (Graph.cliqueCheck face adj search) 501 11 = true := by decide +kernel
private theorem cliques_490_22 : block (Graph.cliqueCheck face adj search) 490 22 = true :=
  block_join (lo := 490) (a := 11) (b := 11) cliques_490_11 cliques_501_11
private theorem cliques_512_11 : block (Graph.cliqueCheck face adj search) 512 11 = true := by decide +kernel
private theorem cliques_523_12 : block (Graph.cliqueCheck face adj search) 523 12 = true := by decide +kernel
private theorem cliques_512_23 : block (Graph.cliqueCheck face adj search) 512 23 = true :=
  block_join (lo := 512) (a := 11) (b := 12) cliques_512_11 cliques_523_12
private theorem cliques_490_45 : block (Graph.cliqueCheck face adj search) 490 45 = true :=
  block_join (lo := 490) (a := 22) (b := 23) cliques_490_22 cliques_512_23
private theorem cliques_446_89 : block (Graph.cliqueCheck face adj search) 446 89 = true :=
  block_join (lo := 446) (a := 44) (b := 45) cliques_446_44 cliques_490_45
private theorem cliques_357_178 : block (Graph.cliqueCheck face adj search) 357 178 = true :=
  block_join (lo := 357) (a := 89) (b := 89) cliques_357_89 cliques_446_89
private theorem cliques_535_11 : block (Graph.cliqueCheck face adj search) 535 11 = true := by decide +kernel
private theorem cliques_546_11 : block (Graph.cliqueCheck face adj search) 546 11 = true := by decide +kernel
private theorem cliques_535_22 : block (Graph.cliqueCheck face adj search) 535 22 = true :=
  block_join (lo := 535) (a := 11) (b := 11) cliques_535_11 cliques_546_11
private theorem cliques_557_11 : block (Graph.cliqueCheck face adj search) 557 11 = true := by decide +kernel
private theorem cliques_568_11 : block (Graph.cliqueCheck face adj search) 568 11 = true := by decide +kernel
private theorem cliques_557_22 : block (Graph.cliqueCheck face adj search) 557 22 = true :=
  block_join (lo := 557) (a := 11) (b := 11) cliques_557_11 cliques_568_11
private theorem cliques_535_44 : block (Graph.cliqueCheck face adj search) 535 44 = true :=
  block_join (lo := 535) (a := 22) (b := 22) cliques_535_22 cliques_557_22
private theorem cliques_579_11 : block (Graph.cliqueCheck face adj search) 579 11 = true := by decide +kernel
private theorem cliques_590_11 : block (Graph.cliqueCheck face adj search) 590 11 = true := by decide +kernel
private theorem cliques_579_22 : block (Graph.cliqueCheck face adj search) 579 22 = true :=
  block_join (lo := 579) (a := 11) (b := 11) cliques_579_11 cliques_590_11
private theorem cliques_601_11 : block (Graph.cliqueCheck face adj search) 601 11 = true := by decide +kernel
private theorem cliques_612_12 : block (Graph.cliqueCheck face adj search) 612 12 = true := by decide +kernel
private theorem cliques_601_23 : block (Graph.cliqueCheck face adj search) 601 23 = true :=
  block_join (lo := 601) (a := 11) (b := 12) cliques_601_11 cliques_612_12
private theorem cliques_579_45 : block (Graph.cliqueCheck face adj search) 579 45 = true :=
  block_join (lo := 579) (a := 22) (b := 23) cliques_579_22 cliques_601_23
private theorem cliques_535_89 : block (Graph.cliqueCheck face adj search) 535 89 = true :=
  block_join (lo := 535) (a := 44) (b := 45) cliques_535_44 cliques_579_45
private theorem cliques_624_11 : block (Graph.cliqueCheck face adj search) 624 11 = true := by decide +kernel
private theorem cliques_635_11 : block (Graph.cliqueCheck face adj search) 635 11 = true := by decide +kernel
private theorem cliques_624_22 : block (Graph.cliqueCheck face adj search) 624 22 = true :=
  block_join (lo := 624) (a := 11) (b := 11) cliques_624_11 cliques_635_11
private theorem cliques_646_11 : block (Graph.cliqueCheck face adj search) 646 11 = true := by decide +kernel
private theorem cliques_657_12 : block (Graph.cliqueCheck face adj search) 657 12 = true := by decide +kernel
private theorem cliques_646_23 : block (Graph.cliqueCheck face adj search) 646 23 = true :=
  block_join (lo := 646) (a := 11) (b := 12) cliques_646_11 cliques_657_12
private theorem cliques_624_45 : block (Graph.cliqueCheck face adj search) 624 45 = true :=
  block_join (lo := 624) (a := 22) (b := 23) cliques_624_22 cliques_646_23
private theorem cliques_669_11 : block (Graph.cliqueCheck face adj search) 669 11 = true := by decide +kernel
private theorem cliques_680_11 : block (Graph.cliqueCheck face adj search) 680 11 = true := by decide +kernel
private theorem cliques_669_22 : block (Graph.cliqueCheck face adj search) 669 22 = true :=
  block_join (lo := 669) (a := 11) (b := 11) cliques_669_11 cliques_680_11
private theorem cliques_691_11 : block (Graph.cliqueCheck face adj search) 691 11 = true := by decide +kernel
private theorem cliques_702_12 : block (Graph.cliqueCheck face adj search) 702 12 = true := by decide +kernel
private theorem cliques_691_23 : block (Graph.cliqueCheck face adj search) 691 23 = true :=
  block_join (lo := 691) (a := 11) (b := 12) cliques_691_11 cliques_702_12
private theorem cliques_669_45 : block (Graph.cliqueCheck face adj search) 669 45 = true :=
  block_join (lo := 669) (a := 22) (b := 23) cliques_669_22 cliques_691_23
private theorem cliques_624_90 : block (Graph.cliqueCheck face adj search) 624 90 = true :=
  block_join (lo := 624) (a := 45) (b := 45) cliques_624_45 cliques_669_45
private theorem cliques_535_179 : block (Graph.cliqueCheck face adj search) 535 179 = true :=
  block_join (lo := 535) (a := 89) (b := 90) cliques_535_89 cliques_624_90
private theorem cliques_357_357 : block (Graph.cliqueCheck face adj search) 357 357 = true :=
  block_join (lo := 357) (a := 178) (b := 179) cliques_357_178 cliques_535_179
private theorem cliques_0_714 : block (Graph.cliqueCheck face adj search) 0 714 = true :=
  block_join (lo := 0) (a := 357) (b := 357) cliques_0_357 cliques_357_357
private theorem cliques_714_11 : block (Graph.cliqueCheck face adj search) 714 11 = true := by decide +kernel
private theorem cliques_725_11 : block (Graph.cliqueCheck face adj search) 725 11 = true := by decide +kernel
private theorem cliques_714_22 : block (Graph.cliqueCheck face adj search) 714 22 = true :=
  block_join (lo := 714) (a := 11) (b := 11) cliques_714_11 cliques_725_11
private theorem cliques_736_11 : block (Graph.cliqueCheck face adj search) 736 11 = true := by decide +kernel
private theorem cliques_747_11 : block (Graph.cliqueCheck face adj search) 747 11 = true := by decide +kernel
private theorem cliques_736_22 : block (Graph.cliqueCheck face adj search) 736 22 = true :=
  block_join (lo := 736) (a := 11) (b := 11) cliques_736_11 cliques_747_11
private theorem cliques_714_44 : block (Graph.cliqueCheck face adj search) 714 44 = true :=
  block_join (lo := 714) (a := 22) (b := 22) cliques_714_22 cliques_736_22
private theorem cliques_758_11 : block (Graph.cliqueCheck face adj search) 758 11 = true := by decide +kernel
private theorem cliques_769_11 : block (Graph.cliqueCheck face adj search) 769 11 = true := by decide +kernel
private theorem cliques_758_22 : block (Graph.cliqueCheck face adj search) 758 22 = true :=
  block_join (lo := 758) (a := 11) (b := 11) cliques_758_11 cliques_769_11
private theorem cliques_780_11 : block (Graph.cliqueCheck face adj search) 780 11 = true := by decide +kernel
private theorem cliques_791_12 : block (Graph.cliqueCheck face adj search) 791 12 = true := by decide +kernel
private theorem cliques_780_23 : block (Graph.cliqueCheck face adj search) 780 23 = true :=
  block_join (lo := 780) (a := 11) (b := 12) cliques_780_11 cliques_791_12
private theorem cliques_758_45 : block (Graph.cliqueCheck face adj search) 758 45 = true :=
  block_join (lo := 758) (a := 22) (b := 23) cliques_758_22 cliques_780_23
private theorem cliques_714_89 : block (Graph.cliqueCheck face adj search) 714 89 = true :=
  block_join (lo := 714) (a := 44) (b := 45) cliques_714_44 cliques_758_45
private theorem cliques_803_11 : block (Graph.cliqueCheck face adj search) 803 11 = true := by decide +kernel
private theorem cliques_814_11 : block (Graph.cliqueCheck face adj search) 814 11 = true := by decide +kernel
private theorem cliques_803_22 : block (Graph.cliqueCheck face adj search) 803 22 = true :=
  block_join (lo := 803) (a := 11) (b := 11) cliques_803_11 cliques_814_11
private theorem cliques_825_11 : block (Graph.cliqueCheck face adj search) 825 11 = true := by decide +kernel
private theorem cliques_836_11 : block (Graph.cliqueCheck face adj search) 836 11 = true := by decide +kernel
private theorem cliques_825_22 : block (Graph.cliqueCheck face adj search) 825 22 = true :=
  block_join (lo := 825) (a := 11) (b := 11) cliques_825_11 cliques_836_11
private theorem cliques_803_44 : block (Graph.cliqueCheck face adj search) 803 44 = true :=
  block_join (lo := 803) (a := 22) (b := 22) cliques_803_22 cliques_825_22
private theorem cliques_847_11 : block (Graph.cliqueCheck face adj search) 847 11 = true := by decide +kernel
private theorem cliques_858_11 : block (Graph.cliqueCheck face adj search) 858 11 = true := by decide +kernel
private theorem cliques_847_22 : block (Graph.cliqueCheck face adj search) 847 22 = true :=
  block_join (lo := 847) (a := 11) (b := 11) cliques_847_11 cliques_858_11
private theorem cliques_869_11 : block (Graph.cliqueCheck face adj search) 869 11 = true := by decide +kernel
private theorem cliques_880_12 : block (Graph.cliqueCheck face adj search) 880 12 = true := by decide +kernel
private theorem cliques_869_23 : block (Graph.cliqueCheck face adj search) 869 23 = true :=
  block_join (lo := 869) (a := 11) (b := 12) cliques_869_11 cliques_880_12
private theorem cliques_847_45 : block (Graph.cliqueCheck face adj search) 847 45 = true :=
  block_join (lo := 847) (a := 22) (b := 23) cliques_847_22 cliques_869_23
private theorem cliques_803_89 : block (Graph.cliqueCheck face adj search) 803 89 = true :=
  block_join (lo := 803) (a := 44) (b := 45) cliques_803_44 cliques_847_45
private theorem cliques_714_178 : block (Graph.cliqueCheck face adj search) 714 178 = true :=
  block_join (lo := 714) (a := 89) (b := 89) cliques_714_89 cliques_803_89
private theorem cliques_892_11 : block (Graph.cliqueCheck face adj search) 892 11 = true := by decide +kernel
private theorem cliques_903_11 : block (Graph.cliqueCheck face adj search) 903 11 = true := by decide +kernel
private theorem cliques_892_22 : block (Graph.cliqueCheck face adj search) 892 22 = true :=
  block_join (lo := 892) (a := 11) (b := 11) cliques_892_11 cliques_903_11
private theorem cliques_914_11 : block (Graph.cliqueCheck face adj search) 914 11 = true := by decide +kernel
private theorem cliques_925_11 : block (Graph.cliqueCheck face adj search) 925 11 = true := by decide +kernel
private theorem cliques_914_22 : block (Graph.cliqueCheck face adj search) 914 22 = true :=
  block_join (lo := 914) (a := 11) (b := 11) cliques_914_11 cliques_925_11
private theorem cliques_892_44 : block (Graph.cliqueCheck face adj search) 892 44 = true :=
  block_join (lo := 892) (a := 22) (b := 22) cliques_892_22 cliques_914_22
private theorem cliques_936_11 : block (Graph.cliqueCheck face adj search) 936 11 = true := by decide +kernel
private theorem cliques_947_11 : block (Graph.cliqueCheck face adj search) 947 11 = true := by decide +kernel
private theorem cliques_936_22 : block (Graph.cliqueCheck face adj search) 936 22 = true :=
  block_join (lo := 936) (a := 11) (b := 11) cliques_936_11 cliques_947_11
private theorem cliques_958_11 : block (Graph.cliqueCheck face adj search) 958 11 = true := by decide +kernel
private theorem cliques_969_12 : block (Graph.cliqueCheck face adj search) 969 12 = true := by decide +kernel
private theorem cliques_958_23 : block (Graph.cliqueCheck face adj search) 958 23 = true :=
  block_join (lo := 958) (a := 11) (b := 12) cliques_958_11 cliques_969_12
private theorem cliques_936_45 : block (Graph.cliqueCheck face adj search) 936 45 = true :=
  block_join (lo := 936) (a := 22) (b := 23) cliques_936_22 cliques_958_23
private theorem cliques_892_89 : block (Graph.cliqueCheck face adj search) 892 89 = true :=
  block_join (lo := 892) (a := 44) (b := 45) cliques_892_44 cliques_936_45
private theorem cliques_981_11 : block (Graph.cliqueCheck face adj search) 981 11 = true := by decide +kernel
private theorem cliques_992_11 : block (Graph.cliqueCheck face adj search) 992 11 = true := by decide +kernel
private theorem cliques_981_22 : block (Graph.cliqueCheck face adj search) 981 22 = true :=
  block_join (lo := 981) (a := 11) (b := 11) cliques_981_11 cliques_992_11
private theorem cliques_1003_11 : block (Graph.cliqueCheck face adj search) 1003 11 = true := by decide +kernel
private theorem cliques_1014_12 : block (Graph.cliqueCheck face adj search) 1014 12 = true := by decide +kernel
private theorem cliques_1003_23 : block (Graph.cliqueCheck face adj search) 1003 23 = true :=
  block_join (lo := 1003) (a := 11) (b := 12) cliques_1003_11 cliques_1014_12
private theorem cliques_981_45 : block (Graph.cliqueCheck face adj search) 981 45 = true :=
  block_join (lo := 981) (a := 22) (b := 23) cliques_981_22 cliques_1003_23
private theorem cliques_1026_11 : block (Graph.cliqueCheck face adj search) 1026 11 = true := by decide +kernel
private theorem cliques_1037_11 : block (Graph.cliqueCheck face adj search) 1037 11 = true := by decide +kernel
private theorem cliques_1026_22 : block (Graph.cliqueCheck face adj search) 1026 22 = true :=
  block_join (lo := 1026) (a := 11) (b := 11) cliques_1026_11 cliques_1037_11
private theorem cliques_1048_11 : block (Graph.cliqueCheck face adj search) 1048 11 = true := by decide +kernel
private theorem cliques_1059_12 : block (Graph.cliqueCheck face adj search) 1059 12 = true := by decide +kernel
private theorem cliques_1048_23 : block (Graph.cliqueCheck face adj search) 1048 23 = true :=
  block_join (lo := 1048) (a := 11) (b := 12) cliques_1048_11 cliques_1059_12
private theorem cliques_1026_45 : block (Graph.cliqueCheck face adj search) 1026 45 = true :=
  block_join (lo := 1026) (a := 22) (b := 23) cliques_1026_22 cliques_1048_23
private theorem cliques_981_90 : block (Graph.cliqueCheck face adj search) 981 90 = true :=
  block_join (lo := 981) (a := 45) (b := 45) cliques_981_45 cliques_1026_45
private theorem cliques_892_179 : block (Graph.cliqueCheck face adj search) 892 179 = true :=
  block_join (lo := 892) (a := 89) (b := 90) cliques_892_89 cliques_981_90
private theorem cliques_714_357 : block (Graph.cliqueCheck face adj search) 714 357 = true :=
  block_join (lo := 714) (a := 178) (b := 179) cliques_714_178 cliques_892_179
private theorem cliques_1071_11 : block (Graph.cliqueCheck face adj search) 1071 11 = true := by decide +kernel
private theorem cliques_1082_11 : block (Graph.cliqueCheck face adj search) 1082 11 = true := by decide +kernel
private theorem cliques_1071_22 : block (Graph.cliqueCheck face adj search) 1071 22 = true :=
  block_join (lo := 1071) (a := 11) (b := 11) cliques_1071_11 cliques_1082_11
private theorem cliques_1093_11 : block (Graph.cliqueCheck face adj search) 1093 11 = true := by decide +kernel
private theorem cliques_1104_11 : block (Graph.cliqueCheck face adj search) 1104 11 = true := by decide +kernel
private theorem cliques_1093_22 : block (Graph.cliqueCheck face adj search) 1093 22 = true :=
  block_join (lo := 1093) (a := 11) (b := 11) cliques_1093_11 cliques_1104_11
private theorem cliques_1071_44 : block (Graph.cliqueCheck face adj search) 1071 44 = true :=
  block_join (lo := 1071) (a := 22) (b := 22) cliques_1071_22 cliques_1093_22
private theorem cliques_1115_11 : block (Graph.cliqueCheck face adj search) 1115 11 = true := by decide +kernel
private theorem cliques_1126_11 : block (Graph.cliqueCheck face adj search) 1126 11 = true := by decide +kernel
private theorem cliques_1115_22 : block (Graph.cliqueCheck face adj search) 1115 22 = true :=
  block_join (lo := 1115) (a := 11) (b := 11) cliques_1115_11 cliques_1126_11
private theorem cliques_1137_11 : block (Graph.cliqueCheck face adj search) 1137 11 = true := by decide +kernel
private theorem cliques_1148_12 : block (Graph.cliqueCheck face adj search) 1148 12 = true := by decide +kernel
private theorem cliques_1137_23 : block (Graph.cliqueCheck face adj search) 1137 23 = true :=
  block_join (lo := 1137) (a := 11) (b := 12) cliques_1137_11 cliques_1148_12
private theorem cliques_1115_45 : block (Graph.cliqueCheck face adj search) 1115 45 = true :=
  block_join (lo := 1115) (a := 22) (b := 23) cliques_1115_22 cliques_1137_23
private theorem cliques_1071_89 : block (Graph.cliqueCheck face adj search) 1071 89 = true :=
  block_join (lo := 1071) (a := 44) (b := 45) cliques_1071_44 cliques_1115_45
private theorem cliques_1160_11 : block (Graph.cliqueCheck face adj search) 1160 11 = true := by decide +kernel
private theorem cliques_1171_11 : block (Graph.cliqueCheck face adj search) 1171 11 = true := by decide +kernel
private theorem cliques_1160_22 : block (Graph.cliqueCheck face adj search) 1160 22 = true :=
  block_join (lo := 1160) (a := 11) (b := 11) cliques_1160_11 cliques_1171_11
private theorem cliques_1182_11 : block (Graph.cliqueCheck face adj search) 1182 11 = true := by decide +kernel
private theorem cliques_1193_11 : block (Graph.cliqueCheck face adj search) 1193 11 = true := by decide +kernel
private theorem cliques_1182_22 : block (Graph.cliqueCheck face adj search) 1182 22 = true :=
  block_join (lo := 1182) (a := 11) (b := 11) cliques_1182_11 cliques_1193_11
private theorem cliques_1160_44 : block (Graph.cliqueCheck face adj search) 1160 44 = true :=
  block_join (lo := 1160) (a := 22) (b := 22) cliques_1160_22 cliques_1182_22
private theorem cliques_1204_11 : block (Graph.cliqueCheck face adj search) 1204 11 = true := by decide +kernel
private theorem cliques_1215_11 : block (Graph.cliqueCheck face adj search) 1215 11 = true := by decide +kernel
private theorem cliques_1204_22 : block (Graph.cliqueCheck face adj search) 1204 22 = true :=
  block_join (lo := 1204) (a := 11) (b := 11) cliques_1204_11 cliques_1215_11
private theorem cliques_1226_11 : block (Graph.cliqueCheck face adj search) 1226 11 = true := by decide +kernel
private theorem cliques_1237_12 : block (Graph.cliqueCheck face adj search) 1237 12 = true := by decide +kernel
private theorem cliques_1226_23 : block (Graph.cliqueCheck face adj search) 1226 23 = true :=
  block_join (lo := 1226) (a := 11) (b := 12) cliques_1226_11 cliques_1237_12
private theorem cliques_1204_45 : block (Graph.cliqueCheck face adj search) 1204 45 = true :=
  block_join (lo := 1204) (a := 22) (b := 23) cliques_1204_22 cliques_1226_23
private theorem cliques_1160_89 : block (Graph.cliqueCheck face adj search) 1160 89 = true :=
  block_join (lo := 1160) (a := 44) (b := 45) cliques_1160_44 cliques_1204_45
private theorem cliques_1071_178 : block (Graph.cliqueCheck face adj search) 1071 178 = true :=
  block_join (lo := 1071) (a := 89) (b := 89) cliques_1071_89 cliques_1160_89
private theorem cliques_1249_11 : block (Graph.cliqueCheck face adj search) 1249 11 = true := by decide +kernel
private theorem cliques_1260_11 : block (Graph.cliqueCheck face adj search) 1260 11 = true := by decide +kernel
private theorem cliques_1249_22 : block (Graph.cliqueCheck face adj search) 1249 22 = true :=
  block_join (lo := 1249) (a := 11) (b := 11) cliques_1249_11 cliques_1260_11
private theorem cliques_1271_11 : block (Graph.cliqueCheck face adj search) 1271 11 = true := by decide +kernel
private theorem cliques_1282_11 : block (Graph.cliqueCheck face adj search) 1282 11 = true := by decide +kernel
private theorem cliques_1271_22 : block (Graph.cliqueCheck face adj search) 1271 22 = true :=
  block_join (lo := 1271) (a := 11) (b := 11) cliques_1271_11 cliques_1282_11
private theorem cliques_1249_44 : block (Graph.cliqueCheck face adj search) 1249 44 = true :=
  block_join (lo := 1249) (a := 22) (b := 22) cliques_1249_22 cliques_1271_22
private theorem cliques_1293_11 : block (Graph.cliqueCheck face adj search) 1293 11 = true := by decide +kernel
private theorem cliques_1304_11 : block (Graph.cliqueCheck face adj search) 1304 11 = true := by decide +kernel
private theorem cliques_1293_22 : block (Graph.cliqueCheck face adj search) 1293 22 = true :=
  block_join (lo := 1293) (a := 11) (b := 11) cliques_1293_11 cliques_1304_11
private theorem cliques_1315_11 : block (Graph.cliqueCheck face adj search) 1315 11 = true := by decide +kernel
private theorem cliques_1326_12 : block (Graph.cliqueCheck face adj search) 1326 12 = true := by decide +kernel
private theorem cliques_1315_23 : block (Graph.cliqueCheck face adj search) 1315 23 = true :=
  block_join (lo := 1315) (a := 11) (b := 12) cliques_1315_11 cliques_1326_12
private theorem cliques_1293_45 : block (Graph.cliqueCheck face adj search) 1293 45 = true :=
  block_join (lo := 1293) (a := 22) (b := 23) cliques_1293_22 cliques_1315_23
private theorem cliques_1249_89 : block (Graph.cliqueCheck face adj search) 1249 89 = true :=
  block_join (lo := 1249) (a := 44) (b := 45) cliques_1249_44 cliques_1293_45
private theorem cliques_1338_11 : block (Graph.cliqueCheck face adj search) 1338 11 = true := by decide +kernel
private theorem cliques_1349_11 : block (Graph.cliqueCheck face adj search) 1349 11 = true := by decide +kernel
private theorem cliques_1338_22 : block (Graph.cliqueCheck face adj search) 1338 22 = true :=
  block_join (lo := 1338) (a := 11) (b := 11) cliques_1338_11 cliques_1349_11
private theorem cliques_1360_11 : block (Graph.cliqueCheck face adj search) 1360 11 = true := by decide +kernel
private theorem cliques_1371_12 : block (Graph.cliqueCheck face adj search) 1371 12 = true := by decide +kernel
private theorem cliques_1360_23 : block (Graph.cliqueCheck face adj search) 1360 23 = true :=
  block_join (lo := 1360) (a := 11) (b := 12) cliques_1360_11 cliques_1371_12
private theorem cliques_1338_45 : block (Graph.cliqueCheck face adj search) 1338 45 = true :=
  block_join (lo := 1338) (a := 22) (b := 23) cliques_1338_22 cliques_1360_23
private theorem cliques_1383_11 : block (Graph.cliqueCheck face adj search) 1383 11 = true := by decide +kernel
private theorem cliques_1394_11 : block (Graph.cliqueCheck face adj search) 1394 11 = true := by decide +kernel
private theorem cliques_1383_22 : block (Graph.cliqueCheck face adj search) 1383 22 = true :=
  block_join (lo := 1383) (a := 11) (b := 11) cliques_1383_11 cliques_1394_11
private theorem cliques_1405_11 : block (Graph.cliqueCheck face adj search) 1405 11 = true := by decide +kernel
private theorem cliques_1416_12 : block (Graph.cliqueCheck face adj search) 1416 12 = true := by decide +kernel
private theorem cliques_1405_23 : block (Graph.cliqueCheck face adj search) 1405 23 = true :=
  block_join (lo := 1405) (a := 11) (b := 12) cliques_1405_11 cliques_1416_12
private theorem cliques_1383_45 : block (Graph.cliqueCheck face adj search) 1383 45 = true :=
  block_join (lo := 1383) (a := 22) (b := 23) cliques_1383_22 cliques_1405_23
private theorem cliques_1338_90 : block (Graph.cliqueCheck face adj search) 1338 90 = true :=
  block_join (lo := 1338) (a := 45) (b := 45) cliques_1338_45 cliques_1383_45
private theorem cliques_1249_179 : block (Graph.cliqueCheck face adj search) 1249 179 = true :=
  block_join (lo := 1249) (a := 89) (b := 90) cliques_1249_89 cliques_1338_90
private theorem cliques_1071_357 : block (Graph.cliqueCheck face adj search) 1071 357 = true :=
  block_join (lo := 1071) (a := 178) (b := 179) cliques_1071_178 cliques_1249_179
private theorem cliques_714_714 : block (Graph.cliqueCheck face adj search) 714 714 = true :=
  block_join (lo := 714) (a := 357) (b := 357) cliques_714_357 cliques_1071_357
private theorem cliques_0_1428 : block (Graph.cliqueCheck face adj search) 0 1428 = true :=
  block_join (lo := 0) (a := 714) (b := 714) cliques_0_714 cliques_714_714

theorem cliques : ∀ u, (Graph.cliqueCheck face adj search) u = true := all_checked cliques_0_1428

end TensorFrontiers.TR10.Cubic.Instance
