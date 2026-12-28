module

public import OrderedB.Jet

/-! A checked factorization after exchanging sample rows zero and thirty-two. -/
@[expose] public section
namespace MultiplicationBudget.OrderedB.OffPoint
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
private def A1 : Fin 33 → F101 := ![83,78,70,8,79,79,79,79,79,89,89,89,65,89,89,89,97,97,97,89,85,3,3,3,9,1,1,1,1,3,4,4,89]
private def A2 : Fin 33 → F101 := ![26,59,26,54,93,85,37,95,89,46,92,65,42,66,31,23,9,18,72,17,37,82,63,50,9,1,2,4,16,15,98,77,33]
private def A3 : Fin 33 → F101 := ![55,90,60,71,97,89,94,17,51,70,8,72,95,48,43,84,31,93,29,6,98,77,29,59,54,1,3,9,81,69,16,28,52]
private def A4 : Fin 33 → F101 := ![67,0,0,0,75,98,53,32,27,77,5,80,91,100,97,37,1,4,64,93,85,81,21,33,59,1,4,16,54,69,37,85,24]
private def A5 : Fin 33 → F101 := ![9,89,52,87,7,35,67,16,80,21,4,100,16,0,0,0,64,17,21,68,27,36,79,56,13,1,5,25,19,100,10,0,76]
private def A6 : Fin 33 → F101 := ![18,37,89,35,50,98,94,60,57,53,15,35,50,8,48,11,43,56,97,52,14,86,11,93,3,1,6,36,84,19,9,47,41]
private def A7 : Fin 33 → F101 := ![96,76,71,12,83,76,88,77,34,71,93,12,88,22,53,72,100,94,61,77,54,94,52,23,34,1,7,49,78,67,26,24,29]
private def A8 : Fin 33 → F101 := ![29,10,2,75,9,72,63,38,1,17,35,18,32,80,34,55,34,70,36,64,42,77,10,34,38,1,8,64,56,21,99,84,63]
private def A9 : Fin 33 → F101 := ![55,65,64,33,7,63,53,4,36,4,36,88,14,11,99,40,92,20,4,19,46,33,95,19,65,1,9,81,97,82,55,2,30]
private def A10 : Fin 33 → F101 := ![6,34,4,60,0,0,0,14,39,94,31,70,66,60,95,6,17,69,32,85,0,68,74,27,37,1,10,100,1,50,0,88,56]
private def A11 : Fin 33 → F101 := ![23,57,35,62,98,68,47,59,43,48,23,56,68,8,88,43,41,47,31,16,100,34,71,6,65,1,11,20,97,24,49,31,100]
private def A12 : Fin 33 → F101 := ![40,49,57,6,9,7,99,18,14,44,23,80,69,22,62,40,15,79,64,35,55,85,10,26,30,1,12,43,31,28,44,93,32]
private def A13 : Fin 33 → F101 := ![49,83,4,49,45,80,87,37,77,2,26,51,66,15,94,29,46,93,62,3,83,17,19,80,56,1,13,68,79,25,52,43,62]
private def A14 : Fin 33 → F101 := ![16,0,16,85,12,67,2,81,23,45,24,58,64,45,24,58,9,25,52,33,89,80,9,47,24,1,14,95,36,85,15,68,82]
private def A15 : Fin 33 → F101 := ![70,29,60,16,56,32,29,86,78,44,54,30,62,78,59,44,14,8,83,84,79,98,56,76,83,1,15,23,24,90,63,86,86]
private def A16 : Fin 33 → F101 := ![82,37,42,55,91,42,46,3,48,42,66,29,40,90,26,91,43,82,85,65,77,1,16,56,25,1,16,54,88,97,31,88,70]
private def A17 : Fin 33 → F101 := ![47,64,8,73,92,49,21,8,35,49,25,54,14,37,23,82,42,7,3,12,88,32,39,60,38,1,17,87,95,77,26,52,5]
private def A18 : Fin 33 → F101 := ![37,93,31,92,46,20,16,75,37,28,100,80,87,58,34,7,3,54,23,49,71,94,76,81,54,1,18,21,37,92,22,18,100]
private def A19 : Fin 33 → F101 := ![17,23,36,29,62,67,48,53,98,63,86,39,54,34,40,98,8,51,29,79,46,71,36,68,32,1,19,58,31,74,84,65,69]
private def A20 : Fin 33 → F101 := ![81,3,91,96,27,35,62,43,52,2,40,42,31,64,68,31,19,77,96,42,63,17,37,54,11,1,20,97,16,7,61,99,96]
private def A21 : Fin 33 → F101 := ![87,8,78,33,3,63,8,95,76,2,42,39,2,94,55,15,26,41,2,26,82,18,75,48,18,1,21,37,56,21,74,97,100]
private def A22 : Fin 33 → F101 := ![26,16,37,28,99,57,15,55,99,71,47,23,89,99,57,15,73,91,8,9,72,77,78,79,51,1,22,80,37,29,30,11,69]
private def A23 : Fin 33 → F101 := ![97,42,13,2,46,48,41,39,89,2,46,94,24,19,33,85,53,7,67,30,10,26,93,10,9,1,23,24,71,74,92,42,49]
private def A24 : Fin 33 → F101 := ![6,21,11,53,68,16,25,92,87,40,51,86,48,54,84,5,10,38,72,12,42,66,69,51,59,1,24,71,92,49,20,72,79]
private def A25 : Fin 33 → F101 := ![86,76,16,84,25,19,58,67,59,87,54,16,45,85,4,76,21,20,77,84,27,64,85,100,54,1,25,19,58,100,61,68,92]
private def A26 : Fin 33 → F101 := ![60,66,65,23,69,77,37,73,80,96,72,91,48,63,22,25,43,7,86,72,55,72,54,43,36,1,26,70,52,13,45,41,50]
private def A27 : Fin 33 → F101 := ![7,54,98,5,25,69,3,97,94,97,94,48,49,59,78,100,87,26,67,20,74,90,6,31,59,1,27,22,80,48,16,75,7]
private def A28 : Fin 33 → F101 := ![55,42,57,96,65,2,53,46,76,19,27,59,47,8,22,78,85,57,46,88,37,9,50,12,1,1,28,77,71,48,11,75,6]
private def A29 : Fin 33 → F101 := ![57,40,57,21,47,50,34,6,73,10,88,76,26,1,29,48,25,18,89,65,60,49,7,29,87,1,29,33,79,35,9,73,31]
private def A30 : Fin 33 → F101 := ![8,57,35,78,38,29,42,10,98,19,65,21,86,40,89,7,24,13,85,98,92,35,40,44,84,1,30,92,81,72,14,86,75]
private def A31 : Fin 33 → F101 := ![59,88,4,64,48,74,10,95,16,58,81,71,16,69,18,27,39,98,46,63,84,76,33,100,14,1,31,52,78,19,59,91,57]
private def A32 : Fin 33 → F101 := ![28,90,36,11,66,92,76,70,18,27,56,77,35,93,47,52,43,63,74,52,30,51,16,22,10,1,32,14,95,34,74,16,34]

private def A : Mat := ![A0,A1,A2,A3,A4,A5,A6,A7,A8,A9,A10,A11,A12,A13,A14,A15,A16,A17,A18,A19,A20,A21,A22,A23,A24,A25,A26,A27,A28,A29,A30,A31,A32]

private theorem sample0 : ∀ j, sampleJac false F101 0 j = A 0 j := by decide +kernel
private theorem sample1 : ∀ j, sampleJac false F101 1 j = A 1 j := by decide +kernel
private theorem sample2 : ∀ j, sampleJac false F101 2 j = A 2 j := by decide +kernel
private theorem sample3 : ∀ j, sampleJac false F101 3 j = A 3 j := by decide +kernel
private theorem sample4 : ∀ j, sampleJac false F101 4 j = A 4 j := by decide +kernel
private theorem sample5 : ∀ j, sampleJac false F101 5 j = A 5 j := by decide +kernel
private theorem sample6 : ∀ j, sampleJac false F101 6 j = A 6 j := by decide +kernel
private theorem sample7 : ∀ j, sampleJac false F101 7 j = A 7 j := by decide +kernel
private theorem sample8 : ∀ j, sampleJac false F101 8 j = A 8 j := by decide +kernel
private theorem sample9 : ∀ j, sampleJac false F101 9 j = A 9 j := by decide +kernel
private theorem sample10 : ∀ j, sampleJac false F101 10 j = A 10 j := by decide +kernel
private theorem sample11 : ∀ j, sampleJac false F101 11 j = A 11 j := by decide +kernel
private theorem sample12 : ∀ j, sampleJac false F101 12 j = A 12 j := by decide +kernel
private theorem sample13 : ∀ j, sampleJac false F101 13 j = A 13 j := by decide +kernel
private theorem sample14 : ∀ j, sampleJac false F101 14 j = A 14 j := by decide +kernel
private theorem sample15 : ∀ j, sampleJac false F101 15 j = A 15 j := by decide +kernel
private theorem sample16 : ∀ j, sampleJac false F101 16 j = A 16 j := by decide +kernel
private theorem sample17 : ∀ j, sampleJac false F101 17 j = A 17 j := by decide +kernel
private theorem sample18 : ∀ j, sampleJac false F101 18 j = A 18 j := by decide +kernel
private theorem sample19 : ∀ j, sampleJac false F101 19 j = A 19 j := by decide +kernel
private theorem sample20 : ∀ j, sampleJac false F101 20 j = A 20 j := by decide +kernel
private theorem sample21 : ∀ j, sampleJac false F101 21 j = A 21 j := by decide +kernel
private theorem sample22 : ∀ j, sampleJac false F101 22 j = A 22 j := by decide +kernel
private theorem sample23 : ∀ j, sampleJac false F101 23 j = A 23 j := by decide +kernel
private theorem sample24 : ∀ j, sampleJac false F101 24 j = A 24 j := by decide +kernel
private theorem sample25 : ∀ j, sampleJac false F101 25 j = A 25 j := by decide +kernel
private theorem sample26 : ∀ j, sampleJac false F101 26 j = A 26 j := by decide +kernel
private theorem sample27 : ∀ j, sampleJac false F101 27 j = A 27 j := by decide +kernel
private theorem sample28 : ∀ j, sampleJac false F101 28 j = A 28 j := by decide +kernel
private theorem sample29 : ∀ j, sampleJac false F101 29 j = A 29 j := by decide +kernel
private theorem sample30 : ∀ j, sampleJac false F101 30 j = A 30 j := by decide +kernel
private theorem sample31 : ∀ j, sampleJac false F101 31 j = A 31 j := by decide +kernel
private theorem sample32 : ∀ j, sampleJac false F101 32 j = A 32 j := by decide +kernel

private theorem checked : sampleJac false F101 = A := by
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
private def lData1 : Fin 33 → F101 := ![21,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lData2 : Fin 33 → F101 := ![37,44,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lData3 : Fin 33 → F101 := ![20,18,54,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lData4 : Fin 33 → F101 := ![6,11,18,57,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lData5 : Fin 33 → F101 := ![40,4,83,96,87,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lData6 : Fin 33 → F101 := ![80,35,62,81,35,86,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lData7 : Fin 33 → F101 := ![90,43,4,18,12,48,61,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lData8 : Fin 33 → F101 := ![84,21,92,8,22,89,49,87,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lData9 : Fin 33 → F101 := ![20,98,11,84,19,22,49,40,85,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lData10 : Fin 33 → F101 := ![94,77,6,28,31,4,40,35,33,54,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lData11 : Fin 33 → F101 := ![91,8,60,93,44,49,7,17,9,6,17,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lData12 : Fin 33 → F101 := ![88,18,70,77,66,62,54,37,70,55,57,66,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lData13 : Fin 33 → F101 := ![27,97,60,25,56,75,46,47,2,82,72,23,57,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lData14 : Fin 33 → F101 := ![15,78,43,34,40,67,86,97,5,16,1,7,35,33,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lData15 : Fin 33 → F101 := ![53,1,19,92,12,67,4,75,26,95,2,11,39,39,50,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lData16 : Fin 33 → F101 := ![39,44,8,90,71,92,32,92,12,72,88,96,54,54,31,51,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lData17 : Fin 33 → F101 := ![63,42,14,28,80,53,53,6,63,60,75,77,25,55,46,14,69,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lData18 : Fin 33 → F101 := ![41,57,2,51,35,61,89,44,95,26,11,77,88,47,78,54,97,4,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lData19 : Fin 33 → F101 := ![98,32,66,94,44,79,26,34,73,4,23,97,61,89,93,31,50,83,6,1,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lData20 : Fin 33 → F101 := ![57,4,41,11,74,18,43,88,65,27,10,7,83,69,75,10,53,72,95,77,1,0,0,0,0,0,0,0,0,0,0,0,0]
private def lData21 : Fin 33 → F101 := ![50,93,68,11,93,83,30,65,33,60,5,4,69,20,5,71,35,65,27,88,5,1,0,0,0,0,0,0,0,0,0,0,0]
private def lData22 : Fin 33 → F101 := ![37,20,25,47,13,23,83,92,40,58,33,24,65,97,75,31,32,27,9,42,46,91,1,0,0,0,0,0,0,0,0,0,0]
private def lData23 : Fin 33 → F101 := ![72,38,56,26,60,4,65,42,64,55,53,17,33,84,55,35,64,0,12,91,51,74,41,1,0,0,0,0,0,0,0,0,0]
private def lData24 : Fin 33 → F101 := ![94,58,31,46,73,39,25,33,40,28,18,47,0,81,23,85,19,47,71,17,49,7,8,46,1,0,0,0,0,0,0,0,0]
private def lData25 : Fin 33 → F101 := ![68,70,8,63,73,13,43,7,67,81,52,55,40,54,63,73,37,88,45,20,93,91,21,61,55,1,0,0,0,0,0,0,0]
private def lData26 : Fin 33 → F101 := ![31,51,38,19,21,77,12,38,17,88,96,27,81,83,18,1,35,22,74,54,33,18,29,31,70,8,1,0,0,0,0,0,0]
private def lData27 : Fin 33 → F101 := ![76,81,50,3,57,76,66,23,54,5,26,79,66,76,6,3,73,82,27,42,70,22,42,8,67,47,51,1,0,0,0,0,0]
private def lData28 : Fin 33 → F101 := ![20,10,46,61,58,16,100,12,50,63,0,54,19,4,22,54,71,37,83,24,98,39,63,74,52,85,32,4,1,0,0,0,0]
private def lData29 : Fin 33 → F101 := ![85,11,76,72,4,74,74,41,75,57,34,88,97,30,19,0,55,9,70,86,81,42,67,11,39,37,63,85,80,1,0,0,0]
private def lData30 : Fin 33 → F101 := ![58,99,62,24,25,17,35,15,75,91,49,6,53,90,68,81,92,96,80,38,40,15,47,70,95,24,79,89,42,62,1,0,0]
private def lData31 : Fin 33 → F101 := ![49,54,84,69,7,77,52,76,64,4,34,63,2,94,32,73,54,50,93,78,65,56,82,1,9,66,4,10,56,38,89,1,0]
private def lData32 : Fin 33 → F101 := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,62,2,16,68,29,32,1]

private def lData : Mat := ![lData0,lData1,lData2,lData3,lData4,lData5,lData6,lData7,lData8,lData9,lData10,lData11,lData12,lData13,lData14,lData15,lData16,lData17,lData18,lData19,lData20,lData21,lData22,lData23,lData24,lData25,lData26,lData27,lData28,lData29,lData30,lData31,lData32]

private def uData0 : Fin 33 → F101 := ![28,90,36,11,66,92,76,70,18,27,56,77,35,93,47,52,43,63,74,52,30,51,16,22,10,1,32,14,95,34,74,16,34]
private def uData1 : Fin 33 → F101 := ![0,6,21,80,6,66,99,23,4,27,24,88,37,55,11,7,2,87,58,7,61,43,71,46,1,81,36,10,26,97,66,72,82]
private def uData2 : Fin 33 → F101 := ![0,0,93,66,13,39,40,28,55,81,95,10,48,63,30,13,47,20,34,7,81,40,84,40,100,36,62,56,3,44,11,54,15]
private def uData3 : Fin 33 → F101 := ![0,0,0,99,88,5,86,24,83,23,93,44,76,58,12,34,31,25,12,78,86,62,56,65,92,13,13,60,76,14,87,41,15]
private def uData4 : Fin 33 → F101 := ![0,0,0,0,19,55,57,12,12,81,70,2,35,52,86,1,37,15,9,81,45,98,96,20,14,38,84,40,64,36,73,29,15]
private def uData5 : Fin 33 → F101 := ![0,0,0,0,0,12,94,37,8,25,15,25,0,30,82,27,57,66,51,14,91,24,69,14,45,74,29,81,71,21,57,49,54]
private def uData6 : Fin 33 → F101 := ![0,0,0,0,0,0,11,8,63,26,55,46,41,61,78,92,61,79,21,6,47,89,34,2,43,45,96,48,15,5,25,4,65]
private def uData7 : Fin 33 → F101 := ![0,0,0,0,0,0,0,37,35,64,81,91,57,83,34,31,11,65,50,37,32,75,100,64,63,3,72,61,99,56,42,74,11]
private def uData8 : Fin 33 → F101 := ![0,0,0,0,0,0,0,0,16,8,97,8,16,18,57,97,54,27,68,62,84,79,74,10,65,62,3,23,33,57,37,95,59]
private def uData9 : Fin 33 → F101 := ![0,0,0,0,0,0,0,0,0,17,46,65,36,30,44,0,79,35,41,44,53,56,70,24,34,2,53,36,63,61,25,69,77]
private def uData10 : Fin 33 → F101 := ![0,0,0,0,0,0,0,0,0,0,25,43,75,30,24,89,78,4,32,68,2,85,28,57,50,81,37,99,36,91,47,52,61]
private def uData11 : Fin 33 → F101 := ![0,0,0,0,0,0,0,0,0,0,0,44,85,26,68,24,56,79,38,47,46,33,25,66,70,99,55,11,78,23,100,91,96]
private def uData12 : Fin 33 → F101 := ![0,0,0,0,0,0,0,0,0,0,0,0,15,36,63,0,25,45,3,17,45,14,15,14,60,97,79,42,73,49,68,97,54]
private def uData13 : Fin 33 → F101 := ![0,0,0,0,0,0,0,0,0,0,0,0,0,84,9,77,3,72,48,97,0,50,6,46,33,56,4,17,29,9,87,62,51]
private def uData14 : Fin 33 → F101 := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,92,55,26,85,39,40,59,47,57,7,40,31,1,38,87,31,70,11,58]
private def uData15 : Fin 33 → F101 := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,67,15,86,39,86,42,74,37,66,92,81,12,38,11,98,80,4,84]
private def uData16 : Fin 33 → F101 := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,89,2,40,86,39,16,4,95,70,11,77,70,18,17,20,14,29]
private def uData17 : Fin 33 → F101 := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,89,96,27,86,41,29,25,50,54,42,90,17,51,76,43,49]
private def uData18 : Fin 33 → F101 := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,41,61,13,86,40,64,49,14,58,80,52,14,36,57,74]
private def uData19 : Fin 33 → F101 := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,17,81,54,10,79,78,32,46,19,4,25,29,10,20]
private def uData20 : Fin 33 → F101 := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,64,29,82,39,2,25,69,35,77,38,47,65,7]
private def uData21 : Fin 33 → F101 := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,18,32,26,32,55,60,34,74,91,26,34,46]
private def uData22 : Fin 33 → F101 := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,29,55,74,100,79,48,76,65,0,33,90]
private def uData23 : Fin 33 → F101 := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,88,10,6,10,2,79,78,83,12,57]
private def uData24 : Fin 33 → F101 := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,12,67,4,77,72,4,49,86,87]
private def uData25 : Fin 33 → F101 := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,17,22,55,59,80,23,66,65]
private def uData26 : Fin 33 → F101 := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,50,95,67,83,17,19,9]
private def uData27 : Fin 33 → F101 := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,21,100,32,31,82,87]
private def uData28 : Fin 33 → F101 := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,34,2,1,49,5]
private def uData29 : Fin 33 → F101 := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,78,62,85]
private def uData30 : Fin 33 → F101 := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,38,16,7]
private def uData31 : Fin 33 → F101 := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,59,98]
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

theorem sampled : (sampleJac false (ZMod 101)).det = 28 := by
  rw [checked]
  have h := congrArg Matrix.det lu
  rw [Matrix.det_mul,Matrix.det_permute,perm,Equiv.Perm.sign_swap (by decide)] at h
  have h' : A.det = -(lo.det * hi.det) := by rw [h]; simp
  rw [h',Matrix.det_of_isLowerTriangular lo lower,Matrix.det_of_isUpperTriangular upper]
  decide +kernel

end
end MultiplicationBudget.OrderedB.OffPoint
