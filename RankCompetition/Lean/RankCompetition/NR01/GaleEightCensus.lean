module

public import RankCompetition.NR01.GaleEightBook

/-! All sign patterns and all patterns of tied slopes are covered. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale.Small

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem check0 : sweep 8 17 15 book8 hint8 0 4 = true := by decide +kernel

private theorem check4 : sweep 8 17 15 book8 hint8 4 4 = true := by decide +kernel

private theorem check8 : sweep 8 17 15 book8 hint8 8 4 = true := by decide +kernel

private theorem check12 : sweep 8 17 15 book8 hint8 12 4 = true := by decide +kernel

private theorem check16 : sweep 8 17 15 book8 hint8 16 4 = true := by decide +kernel

private theorem check20 : sweep 8 17 15 book8 hint8 20 4 = true := by decide +kernel

private theorem check24 : sweep 8 17 15 book8 hint8 24 4 = true := by decide +kernel

private theorem check28 : sweep 8 17 15 book8 hint8 28 4 = true := by decide +kernel

private theorem check32 : sweep 8 17 15 book8 hint8 32 4 = true := by decide +kernel

private theorem check36 : sweep 8 17 15 book8 hint8 36 4 = true := by decide +kernel

private theorem check40 : sweep 8 17 15 book8 hint8 40 4 = true := by decide +kernel

private theorem check44 : sweep 8 17 15 book8 hint8 44 4 = true := by decide +kernel

private theorem check48 : sweep 8 17 15 book8 hint8 48 4 = true := by decide +kernel

private theorem check52 : sweep 8 17 15 book8 hint8 52 4 = true := by decide +kernel

private theorem check56 : sweep 8 17 15 book8 hint8 56 4 = true := by decide +kernel

private theorem check60 : sweep 8 17 15 book8 hint8 60 4 = true := by decide +kernel

private theorem check64 : sweep 8 17 15 book8 hint8 64 4 = true := by decide +kernel

private theorem check68 : sweep 8 17 15 book8 hint8 68 4 = true := by decide +kernel

private theorem check72 : sweep 8 17 15 book8 hint8 72 4 = true := by decide +kernel

private theorem check76 : sweep 8 17 15 book8 hint8 76 4 = true := by decide +kernel

private theorem check80 : sweep 8 17 15 book8 hint8 80 4 = true := by decide +kernel

private theorem check84 : sweep 8 17 15 book8 hint8 84 4 = true := by decide +kernel

private theorem check88 : sweep 8 17 15 book8 hint8 88 4 = true := by decide +kernel

private theorem check92 : sweep 8 17 15 book8 hint8 92 4 = true := by decide +kernel

private theorem check96 : sweep 8 17 15 book8 hint8 96 4 = true := by decide +kernel

private theorem check100 : sweep 8 17 15 book8 hint8 100 4 = true := by decide +kernel

private theorem check104 : sweep 8 17 15 book8 hint8 104 4 = true := by decide +kernel

private theorem check108 : sweep 8 17 15 book8 hint8 108 4 = true := by decide +kernel

private theorem check112 : sweep 8 17 15 book8 hint8 112 4 = true := by decide +kernel

private theorem check116 : sweep 8 17 15 book8 hint8 116 4 = true := by decide +kernel

private theorem check120 : sweep 8 17 15 book8 hint8 120 4 = true := by decide +kernel

private theorem check124 : sweep 8 17 15 book8 hint8 124 4 = true := by decide +kernel

theorem complete8 : Complete 8 17 15 book8 hint8 := by
  intro s hs t ht
  have hu : s < 128 := hs
  by_cases h0 : s < 4
  · exact sweep_at check0 (by omega) h0 ht
  by_cases h4 : s < 8
  · exact sweep_at check4 (by omega) h4 ht
  by_cases h8 : s < 12
  · exact sweep_at check8 (by omega) h8 ht
  by_cases h12 : s < 16
  · exact sweep_at check12 (by omega) h12 ht
  by_cases h16 : s < 20
  · exact sweep_at check16 (by omega) h16 ht
  by_cases h20 : s < 24
  · exact sweep_at check20 (by omega) h20 ht
  by_cases h24 : s < 28
  · exact sweep_at check24 (by omega) h24 ht
  by_cases h28 : s < 32
  · exact sweep_at check28 (by omega) h28 ht
  by_cases h32 : s < 36
  · exact sweep_at check32 (by omega) h32 ht
  by_cases h36 : s < 40
  · exact sweep_at check36 (by omega) h36 ht
  by_cases h40 : s < 44
  · exact sweep_at check40 (by omega) h40 ht
  by_cases h44 : s < 48
  · exact sweep_at check44 (by omega) h44 ht
  by_cases h48 : s < 52
  · exact sweep_at check48 (by omega) h48 ht
  by_cases h52 : s < 56
  · exact sweep_at check52 (by omega) h52 ht
  by_cases h56 : s < 60
  · exact sweep_at check56 (by omega) h56 ht
  by_cases h60 : s < 64
  · exact sweep_at check60 (by omega) h60 ht
  by_cases h64 : s < 68
  · exact sweep_at check64 (by omega) h64 ht
  by_cases h68 : s < 72
  · exact sweep_at check68 (by omega) h68 ht
  by_cases h72 : s < 76
  · exact sweep_at check72 (by omega) h72 ht
  by_cases h76 : s < 80
  · exact sweep_at check76 (by omega) h76 ht
  by_cases h80 : s < 84
  · exact sweep_at check80 (by omega) h80 ht
  by_cases h84 : s < 88
  · exact sweep_at check84 (by omega) h84 ht
  by_cases h88 : s < 92
  · exact sweep_at check88 (by omega) h88 ht
  by_cases h92 : s < 96
  · exact sweep_at check92 (by omega) h92 ht
  by_cases h96 : s < 100
  · exact sweep_at check96 (by omega) h96 ht
  by_cases h100 : s < 104
  · exact sweep_at check100 (by omega) h100 ht
  by_cases h104 : s < 108
  · exact sweep_at check104 (by omega) h104 ht
  by_cases h108 : s < 112
  · exact sweep_at check108 (by omega) h108 ht
  by_cases h112 : s < 116
  · exact sweep_at check112 (by omega) h112 ht
  by_cases h116 : s < 120
  · exact sweep_at check116 (by omega) h116 ht
  by_cases h120 : s < 124
  · exact sweep_at check120 (by omega) h120 ht
  exact sweep_at check124 (by omega) hu ht

end RankCompetition.NR01.Gale.Small
