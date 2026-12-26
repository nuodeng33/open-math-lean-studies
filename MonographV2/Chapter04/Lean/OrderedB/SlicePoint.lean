module

public import OrderedB.Jet

/-! A checked factorization after exchanging sample rows zero and thirty-two. -/
@[expose] public section
namespace MultiplicationBudget.OrderedB.SlicePoint
open Filter Topology Polynomial
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 2000000

set_option maxHeartbeats 0
set_option maxRecDepth 90000
set_option Elab.async false

private abbrev F101 := ZMod 101
private abbrev Mat := Matrix (Fin 33) (Fin 33) F101

private def perm : Equiv.Perm (Fin 33) := Equiv.swap 0 32

private def A0 : Fin 33 → F101 := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0]
private def A1 : Fin 33 → F101 := ![85,94,74,20,75,75,75,75,75,89,89,89,65,95,95,95,97,97,97,89,85,1,1,1,3,1,1,1,1,3,4,2,97]
private def A2 : Fin 33 → F101 := ![28,19,70,91,21,42,67,41,82,46,92,65,42,76,51,2,9,18,72,17,37,38,76,1,83,1,2,4,16,15,98,55,35]
private def A3 : Fin 33 → F101 := ![31,55,3,49,33,99,83,87,59,70,8,72,95,71,11,99,31,93,29,6,98,92,74,60,96,1,3,9,81,69,16,33,70]
private def A4 : Fin 33 → F101 := ![6,73,21,73,85,37,87,43,71,77,5,80,91,61,42,66,1,4,64,93,85,9,36,71,29,1,4,16,54,69,37,67,70]
private def A5 : Fin 33 → F101 := ![69,39,33,96,50,48,89,71,52,21,4,100,16,72,57,11,64,17,21,68,27,76,77,6,5,1,5,25,19,100,10,8,37]
private def A6 : Fin 33 → F101 := ![87,75,33,30,61,63,46,53,15,53,15,35,50,66,93,15,43,56,97,52,14,60,57,32,89,1,6,36,84,19,9,9,38]
private def A7 : Fin 33 → F101 := ![91,22,87,46,33,29,7,44,5,71,93,12,88,79,48,29,100,94,61,77,54,61,23,16,50,1,7,49,78,67,26,77,7]
private def A8 : Fin 33 → F101 := ![89,48,50,57,2,16,14,87,90,17,35,18,32,33,62,29,34,70,36,64,42,66,23,58,47,1,8,64,56,21,99,70,54]
private def A9 : Fin 33 → F101 := ![9,25,79,36,85,58,52,63,62,4,36,88,14,2,18,44,92,20,4,19,46,55,91,99,41,1,9,81,97,82,55,83,50]
private def A10 : Fin 33 → F101 := ![96,7,84,48,0,0,0,42,16,94,31,70,66,55,45,56,17,69,32,85,0,62,14,87,7,1,10,100,1,50,0,47,57]
private def A11 : Fin 33 → F101 := ![12,89,83,72,5,55,90,70,63,48,23,56,68,40,36,13,41,47,31,16,100,85,26,15,11,1,11,20,97,24,49,54,48]
private def A12 : Fin 33 → F101 := ![20,56,94,79,25,98,73,50,95,44,23,80,69,77,15,39,15,79,64,35,55,47,59,12,76,1,12,43,31,28,44,73,7]
private def A13 : Fin 33 → F101 := ![42,96,46,8,28,61,7,32,12,2,26,51,66,36,64,9,46,93,62,3,83,32,12,8,46,1,13,68,79,25,52,83,87]
private def A14 : Fin 33 → F101 := ![99,0,93,8,33,58,56,46,38,45,24,58,64,61,46,27,9,25,52,33,89,10,39,69,3,1,14,95,36,85,15,63,86]
private def A15 : Fin 33 → F101 := ![0,68,78,41,11,64,58,71,55,44,54,30,62,62,21,79,14,8,83,84,79,82,18,10,88,1,15,23,24,90,63,58,6]
private def A16 : Fin 33 → F101 := ![87,92,28,3,4,64,22,19,1,42,66,29,40,43,82,85,43,82,85,65,77,58,19,16,36,1,16,54,88,97,31,60,20]
private def A17 : Fin 33 → F101 := ![14,92,62,86,30,5,31,7,18,49,25,54,14,11,86,8,42,7,3,12,88,25,21,9,36,1,17,87,95,77,26,10,26]
private def A18 : Fin 33 → F101 := ![5,14,72,41,80,26,41,47,38,28,100,80,87,50,92,13,3,54,23,49,71,11,97,17,45,1,18,21,37,92,22,19,16]
private def A19 : Fin 33 → F101 := ![83,14,79,44,11,7,2,99,63,63,86,39,54,82,43,70,8,51,29,79,46,50,41,55,14,1,19,58,31,74,84,32,87]
private def A20 : Fin 33 → F101 := ![39,82,97,99,23,56,79,89,63,2,40,42,31,78,45,22,19,77,96,42,63,84,64,47,90,1,20,97,16,7,61,67,5]
private def A21 : Fin 33 → F101 := ![52,14,86,83,32,66,18,37,70,2,42,39,2,19,96,17,26,41,2,26,82,27,62,72,27,1,21,37,56,21,74,83,49]
private def A22 : Fin 33 → F101 := ![3,68,31,18,15,27,39,42,15,71,47,23,89,98,35,73,73,91,8,9,72,97,13,30,59,1,22,80,37,29,30,67,62]
private def A23 : Fin 33 → F101 := ![91,88,8,9,66,3,72,34,75,2,46,94,24,74,86,44,53,7,67,30,10,90,50,89,70,1,23,24,71,74,92,36,22]
private def A24 : Fin 33 → F101 := ![90,55,24,33,80,1,71,31,37,40,51,86,48,20,76,43,10,38,72,12,42,89,15,55,26,1,24,71,92,49,20,94,4]
private def A25 : Fin 33 → F101 := ![99,51,32,67,85,4,76,46,39,87,54,16,45,47,64,4,21,20,77,84,27,11,73,74,44,1,25,19,58,100,61,78,60]
private def A26 : Fin 33 → F101 := ![64,25,69,99,56,42,11,49,62,96,72,91,48,10,58,20,43,7,86,72,55,81,86,61,91,1,26,70,52,13,45,53,31]
private def A27 : Fin 33 → F101 := ![12,82,74,45,91,33,19,42,23,97,94,48,49,50,37,6,87,26,67,20,74,55,71,47,8,1,27,22,80,48,16,55,66]
private def A28 : Fin 33 → F101 := ![8,19,33,29,18,100,24,78,63,19,27,59,47,18,100,24,85,57,46,88,37,8,22,78,57,1,28,77,71,48,11,93,39]
private def A29 : Fin 33 → F101 := ![86,66,89,70,57,37,9,61,52,10,88,76,26,88,27,83,25,18,89,65,60,4,15,91,71,1,29,33,79,35,9,61,52]
private def A30 : Fin 33 → F101 := ![70,72,7,56,39,59,75,90,74,19,65,21,86,90,74,41,24,13,85,98,92,28,32,15,47,1,30,92,81,72,14,42,60]
private def A31 : Fin 33 → F101 := ![47,76,31,92,18,53,29,23,6,58,81,71,16,18,53,29,39,98,46,63,84,68,88,31,71,1,31,52,78,19,59,94,51]
private def A32 : Fin 33 → F101 := ![70,74,70,27,69,87,6,64,28,27,56,77,35,6,91,62,43,63,74,52,30,64,28,89,68,1,32,14,95,34,74,89,9]

private def A : Mat := ![A0,A1,A2,A3,A4,A5,A6,A7,A8,A9,A10,A11,A12,A13,A14,A15,A16,A17,A18,A19,A20,A21,A22,A23,A24,A25,A26,A27,A28,A29,A30,A31,A32]

private theorem sample0 : ∀ j, sampleJac true F101 0 j = A 0 j := by decide +kernel
private theorem sample1 : ∀ j, sampleJac true F101 1 j = A 1 j := by decide +kernel
private theorem sample2 : ∀ j, sampleJac true F101 2 j = A 2 j := by decide +kernel
private theorem sample3 : ∀ j, sampleJac true F101 3 j = A 3 j := by decide +kernel
private theorem sample4 : ∀ j, sampleJac true F101 4 j = A 4 j := by decide +kernel
private theorem sample5 : ∀ j, sampleJac true F101 5 j = A 5 j := by decide +kernel
private theorem sample6 : ∀ j, sampleJac true F101 6 j = A 6 j := by decide +kernel
private theorem sample7 : ∀ j, sampleJac true F101 7 j = A 7 j := by decide +kernel
private theorem sample8 : ∀ j, sampleJac true F101 8 j = A 8 j := by decide +kernel
private theorem sample9 : ∀ j, sampleJac true F101 9 j = A 9 j := by decide +kernel
private theorem sample10 : ∀ j, sampleJac true F101 10 j = A 10 j := by decide +kernel
private theorem sample11 : ∀ j, sampleJac true F101 11 j = A 11 j := by decide +kernel
private theorem sample12 : ∀ j, sampleJac true F101 12 j = A 12 j := by decide +kernel
private theorem sample13 : ∀ j, sampleJac true F101 13 j = A 13 j := by decide +kernel
private theorem sample14 : ∀ j, sampleJac true F101 14 j = A 14 j := by decide +kernel
private theorem sample15 : ∀ j, sampleJac true F101 15 j = A 15 j := by decide +kernel
private theorem sample16 : ∀ j, sampleJac true F101 16 j = A 16 j := by decide +kernel
private theorem sample17 : ∀ j, sampleJac true F101 17 j = A 17 j := by decide +kernel
private theorem sample18 : ∀ j, sampleJac true F101 18 j = A 18 j := by decide +kernel
private theorem sample19 : ∀ j, sampleJac true F101 19 j = A 19 j := by decide +kernel
private theorem sample20 : ∀ j, sampleJac true F101 20 j = A 20 j := by decide +kernel
private theorem sample21 : ∀ j, sampleJac true F101 21 j = A 21 j := by decide +kernel
private theorem sample22 : ∀ j, sampleJac true F101 22 j = A 22 j := by decide +kernel
private theorem sample23 : ∀ j, sampleJac true F101 23 j = A 23 j := by decide +kernel
private theorem sample24 : ∀ j, sampleJac true F101 24 j = A 24 j := by decide +kernel
private theorem sample25 : ∀ j, sampleJac true F101 25 j = A 25 j := by decide +kernel
private theorem sample26 : ∀ j, sampleJac true F101 26 j = A 26 j := by decide +kernel
private theorem sample27 : ∀ j, sampleJac true F101 27 j = A 27 j := by decide +kernel
private theorem sample28 : ∀ j, sampleJac true F101 28 j = A 28 j := by decide +kernel
private theorem sample29 : ∀ j, sampleJac true F101 29 j = A 29 j := by decide +kernel
private theorem sample30 : ∀ j, sampleJac true F101 30 j = A 30 j := by decide +kernel
private theorem sample31 : ∀ j, sampleJac true F101 31 j = A 31 j := by decide +kernel
private theorem sample32 : ∀ j, sampleJac true F101 32 j = A 32 j := by decide +kernel

private theorem checked : sampleJac true F101 = A := by
  ext i j
  fin_cases i
  · exact sample0 j
  · exact sample1 j
  · exact sample2 j
  · exact sample3 j
  · exact sample4 j
  · exact sample5 j
  · exact sample6 j
  · exact sample7 j
  · exact sample8 j
  · exact sample9 j
  · exact sample10 j
  · exact sample11 j
  · exact sample12 j
  · exact sample13 j
  · exact sample14 j
  · exact sample15 j
  · exact sample16 j
  · exact sample17 j
  · exact sample18 j
  · exact sample19 j
  · exact sample20 j
  · exact sample21 j
  · exact sample22 j
  · exact sample23 j
  · exact sample24 j
  · exact sample25 j
  · exact sample26 j
  · exact sample27 j
  · exact sample28 j
  · exact sample29 j
  · exact sample30 j
  · exact sample31 j
  · exact sample32 j

private def lData0 : Fin 33 → F101 := ![1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lData1 : Fin 33 → F101 := ![95,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lData2 : Fin 33 → F101 := ![61,26,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lData3 : Fin 33 → F101 := ![100,59,41,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lData4 : Fin 33 → F101 := ![78,14,31,38,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lData5 : Fin 33 → F101 := ![89,74,19,30,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lData6 : Fin 33 → F101 := ![20,37,2,21,67,23,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lData7 : Fin 33 → F101 := ![72,81,88,10,84,42,64,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lData8 : Fin 33 → F101 := ![46,85,52,52,25,16,2,54,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lData9 : Fin 33 → F101 := ![16,72,87,27,61,13,9,92,5,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lData10 : Fin 33 → F101 := ![36,97,22,28,23,75,8,73,22,9,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lData11 : Fin 33 → F101 := ![55,63,75,21,23,93,18,11,0,63,13,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lData12 : Fin 33 → F101 := ![58,92,100,77,49,69,2,17,21,79,52,87,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lData13 : Fin 33 → F101 := ![41,64,97,24,79,91,21,84,18,71,68,47,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lData14 : Fin 33 → F101 := ![75,43,51,33,57,3,40,89,87,50,51,48,60,28,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lData15 : Fin 33 → F101 := ![0,100,35,79,36,4,42,57,53,45,0,20,46,78,54,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lData16 : Fin 33 → F101 := ![20,62,33,55,23,4,64,84,86,74,62,95,56,1,11,10,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lData17 : Fin 33 → F101 := ![81,66,35,73,5,33,77,59,49,66,29,78,44,51,75,78,2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lData18 : Fin 33 → F101 := ![65,23,33,93,43,60,90,90,84,54,60,9,73,11,67,12,94,54,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lData19 : Fin 33 → F101 := ![69,63,72,0,13,91,30,88,3,2,40,61,12,60,70,34,18,92,48,1,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lData20 : Fin 33 → F101 := ![2,99,58,2,94,38,85,54,27,21,11,36,98,91,87,62,92,66,70,48,1,0,0,0,0,0,0,0,0,0,0,0,0]
private def lData21 : Fin 33 → F101 := ![70,73,86,30,100,98,78,7,70,13,24,69,33,48,77,46,20,88,28,86,81,1,0,0,0,0,0,0,0,0,0,0,0]
private def lData22 : Fin 33 → F101 := ![39,86,43,15,37,93,3,23,63,95,25,23,19,18,23,32,20,77,40,99,61,40,1,0,0,0,0,0,0,0,0,0,0]
private def lData23 : Fin 33 → F101 := ![72,83,13,38,53,78,17,20,69,76,39,5,58,90,21,14,17,3,70,44,3,12,25,1,0,0,0,0,0,0,0,0,0]
private def lData24 : Fin 33 → F101 := ![59,53,53,31,83,69,29,37,11,42,60,35,36,75,9,15,35,91,64,85,18,43,29,8,1,0,0,0,0,0,0,0,0]
private def lData25 : Fin 33 → F101 := ![75,17,25,59,24,96,18,24,31,37,98,98,11,44,55,25,87,90,88,51,29,33,76,18,68,1,0,0,0,0,0,0,0]
private def lData26 : Fin 33 → F101 := ![24,51,59,15,32,61,93,45,86,62,1,22,93,92,82,39,38,36,92,33,69,27,32,22,59,64,1,0,0,0,0,0,0]
private def lData27 : Fin 33 → F101 := ![55,23,53,6,57,16,96,85,10,83,97,100,62,25,52,4,75,30,11,36,47,94,100,49,54,56,46,1,0,0,0,0,0]
private def lData28 : Fin 33 → F101 := ![3,52,36,96,24,86,99,92,2,18,11,76,13,14,21,64,16,38,15,65,31,10,85,78,74,87,67,85,1,0,0,0,0]
private def lData29 : Fin 33 → F101 := ![7,72,52,54,25,86,71,22,22,10,48,70,55,68,54,22,27,8,60,78,87,86,5,100,72,5,79,12,52,1,0,0,0]
private def lData30 : Fin 33 → F101 := ![1,3,19,23,69,0,55,98,12,61,43,13,20,72,6,42,13,32,89,64,27,62,14,14,27,71,91,2,86,35,1,0,0]
private def lData31 : Fin 33 → F101 := ![5,37,52,72,29,16,84,6,10,86,73,58,100,24,13,70,16,0,23,86,0,94,13,83,18,87,46,44,63,83,39,1,0]
private def lData32 : Fin 33 → F101 := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,65,24,89,25,53,45,32,1]

private def lData : Mat := ![lData0,lData1,lData2,lData3,lData4,lData5,lData6,lData7,lData8,lData9,lData10,lData11,lData12,lData13,lData14,lData15,lData16,lData17,lData18,lData19,lData20,lData21,lData22,lData23,lData24,lData25,lData26,lData27,lData28,lData29,lData30,lData31,lData32]

private def uData0 : Fin 33 → F101 := ![70,74,70,27,69,87,6,64,28,27,56,77,35,6,91,62,43,63,74,52,30,64,28,89,68,1,32,14,95,34,74,89,9]
private def uData1 : Fin 33 → F101 := ![0,33,90,81,85,92,10,55,41,49,21,46,73,30,35,63,52,71,36,98,63,82,68,30,7,7,92,85,66,5,44,31,50]
private def uData2 : Fin 33 → F101 := ![0,0,25,75,66,19,47,60,35,54,69,30,49,41,54,36,74,86,76,54,3,62,34,54,96,61,1,71,80,33,96,82,4]
private def uData3 : Fin 33 → F101 := ![0,0,0,100,57,39,97,1,71,42,36,43,76,60,65,18,32,16,14,41,25,48,49,3,57,17,20,76,72,71,22,82,96]
private def uData4 : Fin 33 → F101 := ![0,0,0,0,7,93,93,59,95,75,17,57,12,66,26,22,85,13,91,18,62,21,44,11,90,15,75,18,38,90,38,62,47]
private def uData5 : Fin 33 → F101 := ![0,0,0,0,0,33,70,85,19,14,47,46,93,26,1,99,38,58,27,54,7,15,89,50,12,33,58,53,31,18,69,55,7]
private def uData6 : Fin 33 → F101 := ![0,0,0,0,0,0,88,82,79,49,54,43,92,49,2,20,71,21,19,49,14,33,80,33,67,4,89,23,2,41,93,79,47]
private def uData7 : Fin 33 → F101 := ![0,0,0,0,0,0,0,96,72,71,58,16,21,3,75,28,51,33,43,52,19,84,97,46,83,12,74,37,53,32,17,40,79]
private def uData8 : Fin 33 → F101 := ![0,0,0,0,0,0,0,0,48,50,38,1,84,32,72,74,69,27,86,79,43,73,8,56,96,7,19,96,80,93,23,63,97]
private def uData9 : Fin 33 → F101 := ![0,0,0,0,0,0,0,0,0,48,62,75,33,44,3,91,31,67,90,15,50,3,70,49,49,84,19,32,35,38,14,96,8]
private def uData10 : Fin 33 → F101 := ![0,0,0,0,0,0,0,0,0,0,40,61,84,76,64,55,6,48,83,86,24,83,33,68,42,1,6,5,70,83,56,98,29]
private def uData11 : Fin 33 → F101 := ![0,0,0,0,0,0,0,0,0,0,0,34,45,24,89,98,29,1,74,45,53,65,46,50,8,93,37,40,52,9,33,10,61]
private def uData12 : Fin 33 → F101 := ![0,0,0,0,0,0,0,0,0,0,0,0,64,53,10,32,58,9,47,96,51,57,46,100,87,0,71,8,12,70,78,47,50]
private def uData13 : Fin 33 → F101 := ![0,0,0,0,0,0,0,0,0,0,0,0,0,5,64,19,28,95,86,64,25,96,75,13,9,2,46,84,0,92,3,26,1]
private def uData14 : Fin 33 → F101 := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,9,99,23,31,24,28,29,65,65,68,50,46,35,12,51,65,63,83,41]
private def uData15 : Fin 33 → F101 := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,78,93,69,58,52,2,41,70,74,91,94,58,74,88,68,96,92]
private def uData16 : Fin 33 → F101 := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,94,97,66,83,75,19,93,69,46,29,26,80,96,72,47,74]
private def uData17 : Fin 33 → F101 := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,88,33,16,88,99,37,47,93,88,60,27,60,38,65,69,3]
private def uData18 : Fin 33 → F101 := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,74,95,32,53,25,45,67,93,66,15,87,5,61,72,37]
private def uData19 : Fin 33 → F101 := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,7,61,18,36,89,48,90,57,48,44,20,94,74]
private def uData20 : Fin 33 → F101 := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,87,67,90,42,74,5,13,95,16,51,61,57,62]
private def uData21 : Fin 33 → F101 := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,65,98,21,96,13,10,81,3,7,54,3,4]
private def uData22 : Fin 33 → F101 := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16,36,8,73,16,8,90,0,24,91,23]
private def uData23 : Fin 33 → F101 := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,37,59,47,74,72,74,28,42,8,64]
private def uData24 : Fin 33 → F101 := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,41,84,8,45,49,67,61,5,51]
private def uData25 : Fin 33 → F101 := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,14,5,57,58,8,97,19,27]
private def uData26 : Fin 33 → F101 := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,58,27,16,39,18,23,55]
private def uData27 : Fin 33 → F101 := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,85,26,34,17,98,73]
private def uData28 : Fin 33 → F101 := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16,13,19,51,2]
private def uData29 : Fin 33 → F101 := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,77,76,87,30]
private def uData30 : Fin 33 → F101 := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,60,51,42]
private def uData31 : Fin 33 → F101 := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,93]
private def uData32 : Fin 33 → F101 := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,82]

private def uData : Mat := ![uData0,uData1,uData2,uData3,uData4,uData5,uData6,uData7,uData8,uData9,uData10,uData11,uData12,uData13,uData14,uData15,uData16,uData17,uData18,uData19,uData20,uData21,uData22,uData23,uData24,uData25,uData26,uData27,uData28,uData29,uData30,uData31,uData32]

private def lo : Mat := fun i j => if i < j then 0 else lData i j

private def hi : Mat := fun i j => if j < i then 0 else uData i j

private theorem lower : lo.IsLowerTriangular := by
  intro i j he
  exact ite_eq_left (show i < j from he)

private theorem upper : hi.IsUpperTriangular := by
  intro i j he
  exact ite_eq_left (show j < i from he)

private theorem row0 : ∀ j, (lo*hi) 0 j = A (perm 0) j := by decide +kernel
private theorem row1 : ∀ j, (lo*hi) 1 j = A (perm 1) j := by decide +kernel
private theorem row2 : ∀ j, (lo*hi) 2 j = A (perm 2) j := by decide +kernel
private theorem row3 : ∀ j, (lo*hi) 3 j = A (perm 3) j := by decide +kernel
private theorem row4 : ∀ j, (lo*hi) 4 j = A (perm 4) j := by decide +kernel
private theorem row5 : ∀ j, (lo*hi) 5 j = A (perm 5) j := by decide +kernel
private theorem row6 : ∀ j, (lo*hi) 6 j = A (perm 6) j := by decide +kernel
private theorem row7 : ∀ j, (lo*hi) 7 j = A (perm 7) j := by decide +kernel
private theorem row8 : ∀ j, (lo*hi) 8 j = A (perm 8) j := by decide +kernel
private theorem row9 : ∀ j, (lo*hi) 9 j = A (perm 9) j := by decide +kernel
private theorem row10 : ∀ j, (lo*hi) 10 j = A (perm 10) j := by decide +kernel
private theorem row11 : ∀ j, (lo*hi) 11 j = A (perm 11) j := by decide +kernel
private theorem row12 : ∀ j, (lo*hi) 12 j = A (perm 12) j := by decide +kernel
private theorem row13 : ∀ j, (lo*hi) 13 j = A (perm 13) j := by decide +kernel
private theorem row14 : ∀ j, (lo*hi) 14 j = A (perm 14) j := by decide +kernel
private theorem row15 : ∀ j, (lo*hi) 15 j = A (perm 15) j := by decide +kernel
private theorem row16 : ∀ j, (lo*hi) 16 j = A (perm 16) j := by decide +kernel
private theorem row17 : ∀ j, (lo*hi) 17 j = A (perm 17) j := by decide +kernel
private theorem row18 : ∀ j, (lo*hi) 18 j = A (perm 18) j := by decide +kernel
private theorem row19 : ∀ j, (lo*hi) 19 j = A (perm 19) j := by decide +kernel
private theorem row20 : ∀ j, (lo*hi) 20 j = A (perm 20) j := by decide +kernel
private theorem row21 : ∀ j, (lo*hi) 21 j = A (perm 21) j := by decide +kernel
private theorem row22 : ∀ j, (lo*hi) 22 j = A (perm 22) j := by decide +kernel
private theorem row23 : ∀ j, (lo*hi) 23 j = A (perm 23) j := by decide +kernel
private theorem row24 : ∀ j, (lo*hi) 24 j = A (perm 24) j := by decide +kernel
private theorem row25 : ∀ j, (lo*hi) 25 j = A (perm 25) j := by decide +kernel
private theorem row26 : ∀ j, (lo*hi) 26 j = A (perm 26) j := by decide +kernel
private theorem row27 : ∀ j, (lo*hi) 27 j = A (perm 27) j := by decide +kernel
private theorem row28 : ∀ j, (lo*hi) 28 j = A (perm 28) j := by decide +kernel
private theorem row29 : ∀ j, (lo*hi) 29 j = A (perm 29) j := by decide +kernel
private theorem row30 : ∀ j, (lo*hi) 30 j = A (perm 30) j := by decide +kernel
private theorem row31 : ∀ j, (lo*hi) 31 j = A (perm 31) j := by decide +kernel
private theorem row32 : ∀ j, (lo*hi) 32 j = A (perm 32) j := by decide +kernel

private theorem lu : lo * hi = A.submatrix perm id := by
  ext i j
  fin_cases i
  · exact row0 j
  · exact row1 j
  · exact row2 j
  · exact row3 j
  · exact row4 j
  · exact row5 j
  · exact row6 j
  · exact row7 j
  · exact row8 j
  · exact row9 j
  · exact row10 j
  · exact row11 j
  · exact row12 j
  · exact row13 j
  · exact row14 j
  · exact row15 j
  · exact row16 j
  · exact row17 j
  · exact row18 j
  · exact row19 j
  · exact row20 j
  · exact row21 j
  · exact row22 j
  · exact row23 j
  · exact row24 j
  · exact row25 j
  · exact row26 j
  · exact row27 j
  · exact row28 j
  · exact row29 j
  · exact row30 j
  · exact row31 j
  · exact row32 j

theorem sampled : (sampleJac true (ZMod 101)).det = 7 := by
  rw [checked]
  have h := congrArg Matrix.det lu
  rw [Matrix.det_mul,Matrix.det_permute,perm,Equiv.Perm.sign_swap (by decide)] at h
  have h' : A.det = -(lo.det * hi.det) := by rw [h]; simp
  rw [h',Matrix.det_of_isLowerTriangular lo lower,Matrix.det_of_isUpperTriangular upper]
  decide +kernel

end
end MultiplicationBudget.OrderedB.SlicePoint
