import BothSeed

namespace Ch10Closure.OneDirection
open Polynomial Ch10Closure.PromotionFullRank StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

theorem odX_poly (j : ℕ) : toPoly (odX j : List ℝ) = X^j := by
  simp [odX,toPoly_listMonom]

theorem slice_1 (z : SeedVector) : odSlice (listSeed z) 1 6 =
    [slot 1 z,slot 2 z,slot 3 z,slot 4 z,slot 5 z,slot 6 z] := by
  rfl

theorem slice_7 (z : SeedVector) : odSlice (listSeed z) 7 4 =
    [slot 7 z,slot 8 z,slot 9 z,slot 10 z] := by
  rfl

theorem slice_11 (z : SeedVector) : odSlice (listSeed z) 11 4 =
    [slot 11 z,slot 12 z,slot 13 z,slot 14 z] := by
  rfl

theorem slice_16 (z : SeedVector) : odSlice (listSeed z) 16 7 =
    [slot 16 z,slot 17 z,slot 18 z,slot 19 z,slot 20 z,slot 21 z,slot 22 z] := by
  rfl

theorem slice_23 (z : SeedVector) : odSlice (listSeed z) 23 7 =
    [slot 23 z,slot 24 z,slot 25 z,slot 26 z,slot 27 z,slot 28 z,slot 29 z] := by
  rfl

theorem slice_31 (z : SeedVector) : odSlice (listSeed z) 31 6 =
    [slot 31 z,slot 32 z,slot 33 z,slot 34 z,slot 35 z,slot 36 z] := by
  rfl

theorem slice_37 (z : SeedVector) : odSlice (listSeed z) 37 6 =
    [slot 37 z,slot 38 z,slot 39 z,slot 40 z,slot 41 z,slot 42 z] := by
  rfl

theorem odH_poly (z : SeedVector) : toPoly (odH (listSeed z)) = (seedPrefix z).H := by
  rw [odH,toPoly_listAdd,odForm_poly,slice_1]
  simp [odX_poly,seedPrefix,Prefix.H]

theorem odL_poly (z : SeedVector) : toPoly (odL (listSeed z) (1/2)) = (seedPrefix z).L := by
  simp only [odL,toPoly_listAdd,toPoly_listScale,odX_poly,listSeed_get z 0 (by decide)]
  simp [seedPrefix,Prefix.L,quartic,slot,neg_div]
  ring

theorem odT_poly (z : SeedVector) : toPoly (odT (listSeed z) (1/2)) = (seedPrefix z).T := by
  rw [odT,toPoly_listMul,odH_poly,odL_poly]; rfl

theorem u_7 (z : SeedVector) :
    toPoly (odForm (odSlice (listSeed z) 7 4) (odU (listSeed z))) = seedU 7 z := by
  rw [odForm_poly,slice_7]
  simp [odU,odH_poly,odX_poly,seedU]
  ring

theorem u_11 (z : SeedVector) :
    toPoly (odForm (odSlice (listSeed z) 11 4) (odU (listSeed z))) = seedU 11 z := by
  rw [odForm_poly,slice_11]
  simp [odU,odH_poly,odX_poly,seedU]
  ring

theorem low_16 (z : SeedVector) :
    toPoly (odForm (odSlice (listSeed z) 16 7) odLow) = seedLow 16 z := by
  rw [odForm_poly,slice_16]
  simp [odLow,odX_poly,seedLow]

theorem low_23 (z : SeedVector) :
    toPoly (odForm (odSlice (listSeed z) 23 7) odLow) = seedLow 23 z := by
  rw [odForm_poly,slice_23]
  simp [odLow,odX_poly,seedLow]

theorem old_31 (z : SeedVector) :
    toPoly (odForm (odSlice (listSeed z) 31 6) (odV (listSeed z) (1/2))) = seedV 31 z := by
  rw [odForm_poly,slice_31]
  simp [odV,odU,odH_poly,odX_poly,seedV,seedU,odT_poly,-one_div]
  ring

theorem old_37 (z : SeedVector) :
    toPoly (odForm (odSlice (listSeed z) 37 6) (odV (listSeed z) (1/2))) = seedV 37 z := by
  rw [odForm_poly,slice_37]
  simp [odV,odU,odH_poly,odX_poly,seedV,seedU,odT_poly,-one_div]
  ring

theorem odA_poly (z : SeedVector) : toPoly (odA (listSeed z) (1/2)) = seedA z := by
  rw [odA,toPoly_listMul,odLeft,odRight,toPoly_listAdd,toPoly_listAdd,odT_poly,u_7,u_11]
  rfl

theorem odG_poly (z : SeedVector) : realG (listSeed z) = seedG z := by
  simp only [realG,odG,odC,toPoly_listAdd,toPoly_listMul,odH_poly,odL_poly,low_16,low_23]
  rw [listSeed_get z 15 (by decide)]
  simp [toPoly,seedG,Prefix.T,slot]
  ring

theorem odF_poly (z : SeedVector) : realF (listSeed z) = seedF z := by
  rw [realF,odF,toPoly_listAdd,toPoly_listAdd,toPoly_listScale,odA_poly,old_31]
  change seedA z + C ((listSeed z).getD 30 0) * realG (listSeed z) + seedV 31 z = _
  rw [odG_poly,listSeed_get z 30 (by decide)]
  rfl

theorem odTarget_poly (z : SeedVector) : realTarget (listSeed z) = seedY z := by
  rw [realTarget,odY,toPoly_listAdd,toPoly_listMul,old_37]
  change realF (listSeed z) * realG (listSeed z) + seedV 37 z = _
  rw [odF_poly,odG_poly];rfl

#print axioms odTarget_poly
end
end Ch10Closure.OneDirection
