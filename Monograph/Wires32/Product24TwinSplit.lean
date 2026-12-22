module

public import Wires32.Product24TwinModel

@[expose] public section

namespace MultiplicationBudget.Product24Twins.Split
set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0
private abbrev M := Matrix (Fin 33) (Fin 33) (ZMod 101)
private def a0 : Fin 33 → ZMod 101 := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0]
private def a1 : Fin 33 → ZMod 101 := ![21,15,85,100,49,49,68,68,68,71,71,71,60,96,96,96,10,52,52,52,53,53,53,96,74,1,1,1,1,99,70,24,29]
private def a2 : Fin 33 → ZMod 101 := ![17,71,13,67,14,28,17,34,35,56,11,44,26,0,0,0,0,18,36,43,39,78,9,65,78,1,2,4,16,37,4,0,24]
private def a3 : Fin 33 → ZMod 101 := ![83,19,5,72,75,23,92,74,60,53,58,17,25,84,50,46,32,20,60,35,27,81,22,68,12,1,3,9,81,30,35,83,60]
private def a4 : Fin 33 → ZMod 101 := ![9,21,24,79,17,68,44,75,89,88,49,77,33,75,98,53,66,100,97,37,80,17,70,30,94,1,4,16,54,52,35,61,96]
private def a5 : Fin 33 → ZMod 101 := ![20,86,55,99,42,8,18,90,28,0,0,0,0,0,0,0,0,18,90,28,0,0,0,0,0,1,5,25,19,97,52,0,0]
private def a6 : Fin 33 → ZMod 101 := ![97,44,27,22,41,44,63,75,74,43,56,97,97,54,21,49,49,17,1,36,18,7,50,50,59,1,6,36,84,84,87,24,59]
private def a7 : Fin 33 → ZMod 101 := ![66,100,29,95,25,74,59,9,37,32,22,68,40,97,73,42,96,82,69,48,91,31,4,38,40,1,7,49,78,34,73,27,8]
private def a8 : Fin 33 → ZMod 101 := ![2,59,18,10,10,80,71,63,93,62,92,30,96,15,19,4,33,61,84,23,62,92,30,96,57,1,8,64,56,58,66,54,37]
private def a9 : Fin 33 → ZMod 101 := ![57,85,80,71,54,82,83,40,8,13,16,84,5,11,99,40,12,91,11,83,46,10,2,41,4,1,9,81,97,19,93,32,23]
private def a10 : Fin 33 → ZMod 101 := ![19,24,25,86,94,31,34,37,64,30,98,3,94,24,38,63,55,31,7,94,24,38,63,55,26,1,10,100,1,65,95,77,64]
private def a11 : Fin 33 → ZMod 101 := ![57,32,75,66,49,34,26,84,64,99,79,65,70,56,10,99,60,7,77,25,61,65,88,87,51,1,11,20,97,19,39,7,87]
private def a12 : Fin 33 → ZMod 101 := ![55,9,20,45,18,14,34,4,71,86,22,37,30,98,65,68,6,24,86,62,36,28,93,29,34,1,12,43,31,77,45,33,6]
private def a13 : Fin 33 → ZMod 101 := ![38,52,73,9,21,71,86,7,72,54,96,64,48,39,2,35,1,37,77,85,79,17,45,59,8,1,13,68,79,34,32,44,92]
private def a14 : Fin 33 → ZMod 101 := ![69,24,36,32,71,85,94,3,83,57,91,60,60,10,39,69,69,14,95,36,53,35,93,93,70,1,14,95,36,36,89,71,11]
private def a15 : Fin 33 → ZMod 101 := ![40,77,19,26,46,84,5,75,8,13,94,41,3,64,51,62,7,22,27,15,13,94,41,3,78,1,15,23,24,19,90,36,30]
private def a16 : Fin 33 → ZMod 101 := ![37,78,26,48,85,47,30,76,64,8,27,44,84,0,0,0,0,100,85,45,85,47,13,34,71,1,16,54,88,67,30,0,19]
private def a17 : Fin 33 → ZMod 101 := ![12,77,26,34,31,22,0,0,0,38,40,46,78,25,21,9,46,29,89,67,59,94,98,52,0,1,17,87,95,3,0,46,87]
private def a18 : Fin 33 → ZMod 101 := ![61,64,48,97,91,22,58,34,7,85,15,12,16,64,41,53,37,48,56,65,20,57,86,81,65,1,18,21,37,83,8,54,89]
private def a19 : Fin 33 → ZMod 101 := ![92,42,97,15,34,40,35,59,89,14,64,76,28,76,30,23,51,8,51,29,15,83,67,30,69,1,19,58,31,38,47,77,16]
private def a20 : Fin 33 → ZMod 101 := ![17,98,54,10,29,75,87,23,9,55,90,44,79,52,30,82,60,20,97,16,81,4,85,8,40,1,20,97,16,93,61,93,100]
private def a21 : Fin 33 → ZMod 101 := ![68,67,79,36,46,57,46,57,89,60,48,59,22,51,61,35,49,56,65,82,21,37,56,38,92,1,21,37,56,38,92,9,70]
private def a22 : Fin 33 → ZMod 101 := ![25,3,40,37,24,23,1,22,43,0,0,0,0,0,0,0,0,61,29,98,0,0,0,0,0,1,22,80,37,22,43,78,0]
private def a23 : Fin 33 → ZMod 101 := ![10,95,36,84,84,13,11,51,12,99,55,7,18,8,83,73,29,63,35,32,59,44,46,75,77,1,23,24,71,96,42,19,16]
private def a24 : Fin 33 → ZMod 101 := ![76,13,13,18,0,0,29,90,27,56,31,80,58,65,45,64,6,9,14,85,21,100,30,47,0,1,24,71,92,97,0,82,24]
private def a25 : Fin 33 → ZMod 101 := ![28,35,16,63,59,61,3,75,11,15,72,55,23,83,55,35,33,49,13,45,81,5,95,3,56,1,25,19,58,72,31,17,76]
private def a26 : Fin 33 → ZMod 101 := ![42,23,67,17,20,15,77,83,53,56,42,11,49,43,7,86,25,63,22,25,66,100,31,83,21,1,26,70,52,48,45,92,19]
private def a27 : Fin 33 → ZMod 101 := ![72,90,15,7,41,97,55,71,47,55,71,47,16,47,57,42,10,51,64,95,1,27,89,26,41,1,27,22,80,96,97,60,62]
private def a28 : Fin 33 → ZMod 101 := ![66,38,37,80,80,18,69,13,92,15,16,20,73,19,27,59,79,88,40,50,63,47,84,44,55,1,28,77,71,42,2,60,72]
private def a29 : Fin 33 → ZMod 101 := ![72,10,38,79,45,93,31,91,74,45,93,39,2,56,8,62,99,26,47,36,3,87,43,54,37,1,29,33,79,17,21,78,85]
private def a30 : Fin 33 → ZMod 101 := ![0,97,57,75,93,63,94,93,72,0,0,0,0,0,0,0,0,63,72,59,0,0,0,0,0,1,30,92,81,29,77,30,0]
private def a31 : Fin 33 → ZMod 101 := ![91,28,16,51,94,86,41,59,38,41,59,38,95,94,86,28,70,82,17,76,15,61,41,52,67,1,31,52,78,94,24,49,12]
private def a32 : Fin 33 → ZMod 101 := ![27,6,34,68,59,70,35,9,25,42,31,30,3,6,91,62,87,17,39,41,5,59,18,22,2,1,32,14,95,60,33,2,71]
private def a : M := ![a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22,a23,a24,a25,a26,a27,a28,a29,a30,a31,a32]
private def b0 : Fin 33 → ZMod 101 := ![46,6,26,65,51,42,74,18,53,5,29,63,82,52,75,21,87,41,8,41,4,61,10,0,84,23,82,58,61,31,25,7,83]
private def b1 : Fin 33 → ZMod 101 := ![63,45,79,35,11,4,57,81,61,78,6,73,43,64,38,30,46,97,96,68,47,76,61,22,29,84,21,84,39,35,71,63,10]
private def b2 : Fin 33 → ZMod 101 := ![50,8,66,78,79,73,25,92,51,84,61,41,45,26,7,24,91,24,38,53,84,11,77,16,15,86,51,88,31,85,80,77,0]
private def b3 : Fin 33 → ZMod 101 := ![90,0,39,44,61,53,19,17,4,78,44,14,30,15,82,72,76,40,51,49,95,14,56,95,80,4,88,62,14,70,69,30,61]
private def b4 : Fin 33 → ZMod 101 := ![79,47,15,53,20,60,32,87,44,91,59,27,84,2,85,39,19,55,98,52,21,81,78,58,51,92,70,45,46,80,61,28,59]
private def b5 : Fin 33 → ZMod 101 := ![34,93,82,31,31,93,22,18,26,58,23,94,76,76,36,29,87,37,40,83,2,22,10,29,5,35,2,36,27,42,57,39,39]
private def b6 : Fin 33 → ZMod 101 := ![84,90,49,17,16,12,39,75,77,65,24,100,90,35,66,8,79,0,89,99,36,56,33,21,95,98,31,91,82,52,8,73,28]
private def b7 : Fin 33 → ZMod 101 := ![98,37,32,60,92,22,13,61,12,6,13,3,28,62,69,85,30,46,79,22,54,36,48,14,10,10,20,0,36,62,47,98,8]
private def b8 : Fin 33 → ZMod 101 := ![60,18,5,71,49,6,83,21,44,55,19,77,92,23,49,71,4,79,35,87,90,85,7,69,56,4,93,77,98,25,67,28,70]
private def b9 : Fin 33 → ZMod 101 := ![7,62,76,17,76,71,57,72,72,14,44,41,43,16,97,77,57,58,72,1,80,90,72,66,34,86,13,18,90,19,27,53,39]
private def b10 : Fin 33 → ZMod 101 := ![11,3,75,53,0,44,13,39,36,82,6,11,46,26,72,65,47,98,44,13,58,42,40,61,62,12,13,93,90,35,4,31,89]
private def b11 : Fin 33 → ZMod 101 := ![1,56,32,51,5,74,1,79,38,22,35,37,64,100,35,19,30,4,87,31,35,46,26,84,41,21,30,69,48,53,43,24,93]
private def b12 : Fin 33 → ZMod 101 := ![18,57,30,22,42,45,19,9,20,42,71,39,15,92,42,93,98,96,48,96,60,46,52,96,94,89,94,67,35,36,35,18,1]
private def b13 : Fin 33 → ZMod 101 := ![6,13,97,22,18,57,3,67,19,97,7,49,51,5,31,47,93,36,42,59,37,46,84,91,83,78,25,49,15,81,41,58,8]
private def b14 : Fin 33 → ZMod 101 := ![36,57,75,39,63,98,92,41,17,14,21,51,17,78,57,82,51,99,68,56,57,99,77,54,55,81,49,41,80,79,15,60,60]
private def b15 : Fin 33 → ZMod 101 := ![30,65,89,66,59,22,18,98,43,45,2,92,14,75,56,55,21,76,30,44,44,49,47,1,89,73,90,28,47,92,0,71,86]
private def b16 : Fin 33 → ZMod 101 := ![9,68,29,7,62,6,74,87,35,24,100,6,41,29,89,63,6,42,95,64,34,73,64,59,18,27,79,74,71,51,72,85,74]
private def b17 : Fin 33 → ZMod 101 := ![62,45,49,88,31,74,61,50,18,85,55,50,70,52,39,52,87,9,68,79,65,18,13,45,52,29,12,7,17,69,81,71,13]
private def b18 : Fin 33 → ZMod 101 := ![69,85,9,69,30,27,22,2,57,25,35,34,8,80,48,73,55,74,9,31,28,86,83,94,82,38,29,84,91,67,62,41,90]
private def b19 : Fin 33 → ZMod 101 := ![53,42,40,15,34,9,85,13,60,99,19,43,16,33,22,25,47,0,12,32,73,94,44,6,34,45,29,15,89,62,66,84,74]
private def b20 : Fin 33 → ZMod 101 := ![34,5,9,33,27,19,22,64,73,96,34,48,29,77,1,88,50,25,82,3,69,84,84,8,43,49,68,36,97,16,46,5,91]
private def b21 : Fin 33 → ZMod 101 := ![32,87,18,50,14,46,15,20,90,44,73,3,49,0,90,37,44,52,47,39,38,56,32,20,63,65,74,98,13,71,10,21,3]
private def b22 : Fin 33 → ZMod 101 := ![16,58,32,80,2,96,59,17,7,78,84,29,2,13,9,55,62,91,31,52,56,77,56,31,13,64,2,58,5,7,81,45,46]
private def b23 : Fin 33 → ZMod 101 := ![35,51,74,26,72,41,10,74,38,47,4,7,22,100,32,33,84,96,8,12,76,19,34,95,21,12,22,69,17,40,57,16,70]
private def b24 : Fin 33 → ZMod 101 := ![98,13,56,73,17,72,39,78,11,91,66,34,94,29,14,71,86,13,12,57,50,74,57,76,3,80,50,63,89,1,41,56,53]
private def b25 : Fin 33 → ZMod 101 := ![1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def b26 : Fin 33 → ZMod 101 := ![25,32,55,71,100,57,64,91,81,10,50,56,28,20,49,34,19,30,83,19,37,63,87,61,27,78,7,33,72,77,71,89,41]
private def b27 : Fin 33 → ZMod 101 := ![12,71,83,93,1,23,16,95,100,65,50,19,80,5,28,41,97,5,50,2,20,27,15,6,36,85,96,61,29,73,3,44,84]
private def b28 : Fin 33 → ZMod 101 := ![100,60,91,24,69,30,80,33,28,63,18,31,13,67,96,44,59,28,33,23,73,30,57,84,16,52,13,7,58,29,56,65,86]
private def b29 : Fin 33 → ZMod 101 := ![6,73,62,97,25,53,46,44,81,58,18,37,71,13,51,84,45,40,72,30,87,44,39,15,38,42,53,77,99,14,68,100,35]
private def b30 : Fin 33 → ZMod 101 := ![88,18,86,1,11,4,73,52,30,52,36,56,29,75,24,51,2,92,54,59,41,23,85,1,7,76,66,95,98,10,71,85,65]
private def b31 : Fin 33 → ZMod 101 := ![98,88,36,45,78,43,25,77,31,3,97,42,92,22,46,54,76,38,25,16,33,48,95,76,64,85,50,93,31,74,12,43,82]
private def b32 : Fin 33 → ZMod 101 := ![85,7,43,75,37,15,84,92,66,26,21,59,23,19,68,80,16,80,68,19,23,59,21,26,66,92,84,15,37,75,43,7,85]
private def b : M := ![b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29,b30,b31,b32]
private theorem j0 : ∀ j, twinJac false (ZMod 101) 0 j = a 0 j := by decide +kernel
private theorem j1 : ∀ j, twinJac false (ZMod 101) 1 j = a 1 j := by decide +kernel
private theorem j2 : ∀ j, twinJac false (ZMod 101) 2 j = a 2 j := by decide +kernel
private theorem j3 : ∀ j, twinJac false (ZMod 101) 3 j = a 3 j := by decide +kernel
private theorem j4 : ∀ j, twinJac false (ZMod 101) 4 j = a 4 j := by decide +kernel
private theorem j5 : ∀ j, twinJac false (ZMod 101) 5 j = a 5 j := by decide +kernel
private theorem j6 : ∀ j, twinJac false (ZMod 101) 6 j = a 6 j := by decide +kernel
private theorem j7 : ∀ j, twinJac false (ZMod 101) 7 j = a 7 j := by decide +kernel
private theorem j8 : ∀ j, twinJac false (ZMod 101) 8 j = a 8 j := by decide +kernel
private theorem j9 : ∀ j, twinJac false (ZMod 101) 9 j = a 9 j := by decide +kernel
private theorem j10 : ∀ j, twinJac false (ZMod 101) 10 j = a 10 j := by decide +kernel
private theorem j11 : ∀ j, twinJac false (ZMod 101) 11 j = a 11 j := by decide +kernel
private theorem j12 : ∀ j, twinJac false (ZMod 101) 12 j = a 12 j := by decide +kernel
private theorem j13 : ∀ j, twinJac false (ZMod 101) 13 j = a 13 j := by decide +kernel
private theorem j14 : ∀ j, twinJac false (ZMod 101) 14 j = a 14 j := by decide +kernel
private theorem j15 : ∀ j, twinJac false (ZMod 101) 15 j = a 15 j := by decide +kernel
private theorem j16 : ∀ j, twinJac false (ZMod 101) 16 j = a 16 j := by decide +kernel
private theorem j17 : ∀ j, twinJac false (ZMod 101) 17 j = a 17 j := by decide +kernel
private theorem j18 : ∀ j, twinJac false (ZMod 101) 18 j = a 18 j := by decide +kernel
private theorem j19 : ∀ j, twinJac false (ZMod 101) 19 j = a 19 j := by decide +kernel
private theorem j20 : ∀ j, twinJac false (ZMod 101) 20 j = a 20 j := by decide +kernel
private theorem j21 : ∀ j, twinJac false (ZMod 101) 21 j = a 21 j := by decide +kernel
private theorem j22 : ∀ j, twinJac false (ZMod 101) 22 j = a 22 j := by decide +kernel
private theorem j23 : ∀ j, twinJac false (ZMod 101) 23 j = a 23 j := by decide +kernel
private theorem j24 : ∀ j, twinJac false (ZMod 101) 24 j = a 24 j := by decide +kernel
private theorem j25 : ∀ j, twinJac false (ZMod 101) 25 j = a 25 j := by decide +kernel
private theorem j26 : ∀ j, twinJac false (ZMod 101) 26 j = a 26 j := by decide +kernel
private theorem j27 : ∀ j, twinJac false (ZMod 101) 27 j = a 27 j := by decide +kernel
private theorem j28 : ∀ j, twinJac false (ZMod 101) 28 j = a 28 j := by decide +kernel
private theorem j29 : ∀ j, twinJac false (ZMod 101) 29 j = a 29 j := by decide +kernel
private theorem j30 : ∀ j, twinJac false (ZMod 101) 30 j = a 30 j := by decide +kernel
private theorem j31 : ∀ j, twinJac false (ZMod 101) 31 j = a 31 j := by decide +kernel
private theorem j32 : ∀ j, twinJac false (ZMod 101) 32 j = a 32 j := by decide +kernel
private theorem jall : twinJac false (ZMod 101) = a := by
  ext i j
  fin_cases i
  · exact j0 j
  · exact j1 j
  · exact j2 j
  · exact j3 j
  · exact j4 j
  · exact j5 j
  · exact j6 j
  · exact j7 j
  · exact j8 j
  · exact j9 j
  · exact j10 j
  · exact j11 j
  · exact j12 j
  · exact j13 j
  · exact j14 j
  · exact j15 j
  · exact j16 j
  · exact j17 j
  · exact j18 j
  · exact j19 j
  · exact j20 j
  · exact j21 j
  · exact j22 j
  · exact j23 j
  · exact j24 j
  · exact j25 j
  · exact j26 j
  · exact j27 j
  · exact j28 j
  · exact j29 j
  · exact j30 j
  · exact j31 j
  · exact j32 j
private theorem p0 : ∀ j, (a*b) 0 j = (1:M) 0 j := by decide +kernel
private theorem p1 : ∀ j, (a*b) 1 j = (1:M) 1 j := by decide +kernel
private theorem p2 : ∀ j, (a*b) 2 j = (1:M) 2 j := by decide +kernel
private theorem p3 : ∀ j, (a*b) 3 j = (1:M) 3 j := by decide +kernel
private theorem p4 : ∀ j, (a*b) 4 j = (1:M) 4 j := by decide +kernel
private theorem p5 : ∀ j, (a*b) 5 j = (1:M) 5 j := by decide +kernel
private theorem p6 : ∀ j, (a*b) 6 j = (1:M) 6 j := by decide +kernel
private theorem p7 : ∀ j, (a*b) 7 j = (1:M) 7 j := by decide +kernel
private theorem p8 : ∀ j, (a*b) 8 j = (1:M) 8 j := by decide +kernel
private theorem p9 : ∀ j, (a*b) 9 j = (1:M) 9 j := by decide +kernel
private theorem p10 : ∀ j, (a*b) 10 j = (1:M) 10 j := by decide +kernel
private theorem p11 : ∀ j, (a*b) 11 j = (1:M) 11 j := by decide +kernel
private theorem p12 : ∀ j, (a*b) 12 j = (1:M) 12 j := by decide +kernel
private theorem p13 : ∀ j, (a*b) 13 j = (1:M) 13 j := by decide +kernel
private theorem p14 : ∀ j, (a*b) 14 j = (1:M) 14 j := by decide +kernel
private theorem p15 : ∀ j, (a*b) 15 j = (1:M) 15 j := by decide +kernel
private theorem p16 : ∀ j, (a*b) 16 j = (1:M) 16 j := by decide +kernel
private theorem p17 : ∀ j, (a*b) 17 j = (1:M) 17 j := by decide +kernel
private theorem p18 : ∀ j, (a*b) 18 j = (1:M) 18 j := by decide +kernel
private theorem p19 : ∀ j, (a*b) 19 j = (1:M) 19 j := by decide +kernel
private theorem p20 : ∀ j, (a*b) 20 j = (1:M) 20 j := by decide +kernel
private theorem p21 : ∀ j, (a*b) 21 j = (1:M) 21 j := by decide +kernel
private theorem p22 : ∀ j, (a*b) 22 j = (1:M) 22 j := by decide +kernel
private theorem p23 : ∀ j, (a*b) 23 j = (1:M) 23 j := by decide +kernel
private theorem p24 : ∀ j, (a*b) 24 j = (1:M) 24 j := by decide +kernel
private theorem p25 : ∀ j, (a*b) 25 j = (1:M) 25 j := by decide +kernel
private theorem p26 : ∀ j, (a*b) 26 j = (1:M) 26 j := by decide +kernel
private theorem p27 : ∀ j, (a*b) 27 j = (1:M) 27 j := by decide +kernel
private theorem p28 : ∀ j, (a*b) 28 j = (1:M) 28 j := by decide +kernel
private theorem p29 : ∀ j, (a*b) 29 j = (1:M) 29 j := by decide +kernel
private theorem p30 : ∀ j, (a*b) 30 j = (1:M) 30 j := by decide +kernel
private theorem p31 : ∀ j, (a*b) 31 j = (1:M) 31 j := by decide +kernel
private theorem p32 : ∀ j, (a*b) 32 j = (1:M) 32 j := by decide +kernel
private theorem pall : (a*b) = (1:M) := by
  ext i j
  fin_cases i
  · exact p0 j
  · exact p1 j
  · exact p2 j
  · exact p3 j
  · exact p4 j
  · exact p5 j
  · exact p6 j
  · exact p7 j
  · exact p8 j
  · exact p9 j
  · exact p10 j
  · exact p11 j
  · exact p12 j
  · exact p13 j
  · exact p14 j
  · exact p15 j
  · exact p16 j
  · exact p17 j
  · exact p18 j
  · exact p19 j
  · exact p20 j
  · exact p21 j
  · exact p22 j
  · exact p23 j
  · exact p24 j
  · exact p25 j
  · exact p26 j
  · exact p27 j
  · exact p28 j
  · exact p29 j
  · exact p30 j
  · exact p31 j
  · exact p32 j
theorem unit : IsUnit (twinJac false (ZMod 101)).det := by
  rw [jall]
  refine isUnit_iff_exists_inv.mpr ⟨b.det, ?_⟩
  rw [← Matrix.det_mul,pall,Matrix.det_one]
end MultiplicationBudget.Product24Twins.Split
