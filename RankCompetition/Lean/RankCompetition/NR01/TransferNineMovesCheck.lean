module

public import RankCompetition.NR01.TransferNineMovesData
public import RankCompetition.NR01.TransferNineRosterRows

/-! The bit indexed by the union mask records whether that
mask has five bits. Each packed neighbor list must
match the increasing enumeration of these indices. -/

@[expose] public section
set_option autoImplicit false
open Finset

namespace RankCompetition.NR01.Odd.Nine.MoveOps

def fives : ℕ := 0x10116011616680116166816686880011616681668688016686880688080000116166816686880166868806880800016686880688080006880800080000000

def neighbors (p i : ℕ) : List ℕ :=
  (List.range (maskCount p)).filter (fun j => fives.testBit (tile p i ||| tile p j))

def checkRow (p : ℕ) : Bool :=
  ((List.range (maskCount p)).map (tile p) == roster[p]?.getD []) &&
    (List.range (maskCount p)).all (fun i => (List.range 5).map (moves p i) == neighbors p i)

abbrev Batch (i n : ℕ) := (List.range' i n).all checkRow = true

lemma Batch.combine {i n m : ℕ} (a : Batch i n) (b : Batch (i+n) m) :
    Batch i (n+m) := by
  unfold Batch at *
  rw [← List.range'_append_1,List.all_append,Bool.and_eq_true]
  exact ⟨a,b⟩

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private theorem checked_0 : Batch 0 6 := by decide +kernel

private theorem checked_6 : Batch 6 6 := by decide +kernel

private theorem checked_12 : Batch 12 6 := by decide +kernel

private theorem checked_18 : Batch 18 6 := by decide +kernel

private theorem checked_24 : Batch 24 6 := by decide +kernel

private theorem checked_30 : Batch 30 6 := by decide +kernel

private theorem checked_36 : Batch 36 6 := by decide +kernel

private theorem checked_42 : Batch 42 6 := by decide +kernel

private theorem checked_48 : Batch 48 6 := by decide +kernel

private theorem checked_54 : Batch 54 6 := by decide +kernel

private theorem checked_60 : Batch 60 6 := by decide +kernel

private theorem checked_66 : Batch 66 6 := by decide +kernel

private theorem checked_72 : Batch 72 6 := by decide +kernel

private theorem checked_78 : Batch 78 6 := by decide +kernel

private theorem checked_84 : Batch 84 6 := by decide +kernel

private theorem checked_90 : Batch 90 6 := by decide +kernel

private theorem checked_96 : Batch 96 6 := by decide +kernel

private theorem checked_102 : Batch 102 6 := by decide +kernel

private theorem checked_108 : Batch 108 6 := by decide +kernel

private theorem checked_114 : Batch 114 6 := by decide +kernel

private theorem checked_120 : Batch 120 6 := by decide +kernel

private theorem checked_126 : Batch 126 6 := by decide +kernel

private theorem checked_132 : Batch 132 6 := by decide +kernel

private theorem checked_138 : Batch 138 6 := by decide +kernel

private theorem checked_144 : Batch 144 6 := by decide +kernel

private theorem checked_150 : Batch 150 6 := by decide +kernel

private theorem checked_156 : Batch 156 6 := by decide +kernel

private theorem checked_162 : Batch 162 6 := by decide +kernel

private theorem checked_168 : Batch 168 6 := by decide +kernel

private theorem checked_174 : Batch 174 6 := by decide +kernel

private theorem checked_180 : Batch 180 6 := by decide +kernel

private theorem checked_186 : Batch 186 6 := by decide +kernel

private theorem checked_192 : Batch 192 6 := by decide +kernel

private theorem checked_198 : Batch 198 6 := by decide +kernel

private theorem checked_204 : Batch 204 6 := by decide +kernel

private theorem checked_210 : Batch 210 6 := by decide +kernel

private theorem checked_216 : Batch 216 6 := by decide +kernel

private theorem checked_222 : Batch 222 6 := by decide +kernel

private theorem checked_228 : Batch 228 6 := by decide +kernel

private theorem checked_234 : Batch 234 6 := by decide +kernel

private theorem checked_240 : Batch 240 6 := by decide +kernel

private theorem checked_246 : Batch 246 6 := by decide +kernel

private theorem checked_252 : Batch 252 6 := by decide +kernel

private theorem checked_258 : Batch 258 6 := by decide +kernel

private theorem checked_264 : Batch 264 6 := by decide +kernel

private theorem checked_270 : Batch 270 6 := by decide +kernel

private theorem cover_0_12 : Batch 0 12 :=
  Batch.combine (i := 0) (n := 6) (m := 6) checked_0 checked_6

private theorem cover_12_12 : Batch 12 12 :=
  Batch.combine (i := 12) (n := 6) (m := 6) checked_12 checked_18

private theorem cover_24_12 : Batch 24 12 :=
  Batch.combine (i := 24) (n := 6) (m := 6) checked_24 checked_30

private theorem cover_36_12 : Batch 36 12 :=
  Batch.combine (i := 36) (n := 6) (m := 6) checked_36 checked_42

private theorem cover_48_12 : Batch 48 12 :=
  Batch.combine (i := 48) (n := 6) (m := 6) checked_48 checked_54

private theorem cover_60_12 : Batch 60 12 :=
  Batch.combine (i := 60) (n := 6) (m := 6) checked_60 checked_66

private theorem cover_72_12 : Batch 72 12 :=
  Batch.combine (i := 72) (n := 6) (m := 6) checked_72 checked_78

private theorem cover_84_12 : Batch 84 12 :=
  Batch.combine (i := 84) (n := 6) (m := 6) checked_84 checked_90

private theorem cover_96_12 : Batch 96 12 :=
  Batch.combine (i := 96) (n := 6) (m := 6) checked_96 checked_102

private theorem cover_108_12 : Batch 108 12 :=
  Batch.combine (i := 108) (n := 6) (m := 6) checked_108 checked_114

private theorem cover_120_12 : Batch 120 12 :=
  Batch.combine (i := 120) (n := 6) (m := 6) checked_120 checked_126

private theorem cover_132_12 : Batch 132 12 :=
  Batch.combine (i := 132) (n := 6) (m := 6) checked_132 checked_138

private theorem cover_144_12 : Batch 144 12 :=
  Batch.combine (i := 144) (n := 6) (m := 6) checked_144 checked_150

private theorem cover_156_12 : Batch 156 12 :=
  Batch.combine (i := 156) (n := 6) (m := 6) checked_156 checked_162

private theorem cover_168_12 : Batch 168 12 :=
  Batch.combine (i := 168) (n := 6) (m := 6) checked_168 checked_174

private theorem cover_180_12 : Batch 180 12 :=
  Batch.combine (i := 180) (n := 6) (m := 6) checked_180 checked_186

private theorem cover_192_12 : Batch 192 12 :=
  Batch.combine (i := 192) (n := 6) (m := 6) checked_192 checked_198

private theorem cover_204_12 : Batch 204 12 :=
  Batch.combine (i := 204) (n := 6) (m := 6) checked_204 checked_210

private theorem cover_216_12 : Batch 216 12 :=
  Batch.combine (i := 216) (n := 6) (m := 6) checked_216 checked_222

private theorem cover_228_12 : Batch 228 12 :=
  Batch.combine (i := 228) (n := 6) (m := 6) checked_228 checked_234

private theorem cover_240_12 : Batch 240 12 :=
  Batch.combine (i := 240) (n := 6) (m := 6) checked_240 checked_246

private theorem cover_252_12 : Batch 252 12 :=
  Batch.combine (i := 252) (n := 6) (m := 6) checked_252 checked_258

private theorem cover_264_12 : Batch 264 12 :=
  Batch.combine (i := 264) (n := 6) (m := 6) checked_264 checked_270

private theorem cover_0_24 : Batch 0 24 :=
  Batch.combine (i := 0) (n := 12) (m := 12) cover_0_12 cover_12_12

private theorem cover_24_24 : Batch 24 24 :=
  Batch.combine (i := 24) (n := 12) (m := 12) cover_24_12 cover_36_12

private theorem cover_48_24 : Batch 48 24 :=
  Batch.combine (i := 48) (n := 12) (m := 12) cover_48_12 cover_60_12

private theorem cover_72_24 : Batch 72 24 :=
  Batch.combine (i := 72) (n := 12) (m := 12) cover_72_12 cover_84_12

private theorem cover_96_24 : Batch 96 24 :=
  Batch.combine (i := 96) (n := 12) (m := 12) cover_96_12 cover_108_12

private theorem cover_120_24 : Batch 120 24 :=
  Batch.combine (i := 120) (n := 12) (m := 12) cover_120_12 cover_132_12

private theorem cover_144_24 : Batch 144 24 :=
  Batch.combine (i := 144) (n := 12) (m := 12) cover_144_12 cover_156_12

private theorem cover_168_24 : Batch 168 24 :=
  Batch.combine (i := 168) (n := 12) (m := 12) cover_168_12 cover_180_12

private theorem cover_192_24 : Batch 192 24 :=
  Batch.combine (i := 192) (n := 12) (m := 12) cover_192_12 cover_204_12

private theorem cover_216_24 : Batch 216 24 :=
  Batch.combine (i := 216) (n := 12) (m := 12) cover_216_12 cover_228_12

private theorem cover_240_24 : Batch 240 24 :=
  Batch.combine (i := 240) (n := 12) (m := 12) cover_240_12 cover_252_12

private theorem cover_0_48 : Batch 0 48 :=
  Batch.combine (i := 0) (n := 24) (m := 24) cover_0_24 cover_24_24

private theorem cover_48_48 : Batch 48 48 :=
  Batch.combine (i := 48) (n := 24) (m := 24) cover_48_24 cover_72_24

private theorem cover_96_48 : Batch 96 48 :=
  Batch.combine (i := 96) (n := 24) (m := 24) cover_96_24 cover_120_24

private theorem cover_144_48 : Batch 144 48 :=
  Batch.combine (i := 144) (n := 24) (m := 24) cover_144_24 cover_168_24

private theorem cover_192_48 : Batch 192 48 :=
  Batch.combine (i := 192) (n := 24) (m := 24) cover_192_24 cover_216_24

private theorem cover_240_36 : Batch 240 36 :=
  Batch.combine (i := 240) (n := 24) (m := 12) cover_240_24 cover_264_12

private theorem cover_0_96 : Batch 0 96 :=
  Batch.combine (i := 0) (n := 48) (m := 48) cover_0_48 cover_48_48

private theorem cover_96_96 : Batch 96 96 :=
  Batch.combine (i := 96) (n := 48) (m := 48) cover_96_48 cover_144_48

private theorem cover_192_84 : Batch 192 84 :=
  Batch.combine (i := 192) (n := 48) (m := 36) cover_192_48 cover_240_36

private theorem cover_0_192 : Batch 0 192 :=
  Batch.combine (i := 0) (n := 96) (m := 96) cover_0_96 cover_96_96

private theorem cover_0_276 : Batch 0 276 :=
  Batch.combine (i := 0) (n := 192) (m := 84) cover_0_192 cover_192_84

theorem all_batches : Batch 0 276 := cover_0_276

theorem correct (p : Fin 276) : checkRow p.val = true := by
  exact List.all_eq_true.mp all_batches _ (List.mem_range'.mpr ⟨p.val,p.isLt,by simp⟩)

end RankCompetition.NR01.Odd.Nine.MoveOps
