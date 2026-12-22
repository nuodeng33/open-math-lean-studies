module

public import Wires32.Product24TwinModel

@[expose] public section

namespace MultiplicationBudget.Product24Twins.Conjugate
set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0
private abbrev M := Matrix (Fin 33) (Fin 33) (ZMod 101)
private def a0 : Fin 33 → ZMod 101 := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0]
private def a1 : Fin 33 → ZMod 101 := ![40,18,1,19,49,49,68,68,68,66,66,66,70,56,56,56,90,52,52,52,53,53,53,96,74,1,1,1,1,99,70,29,29]
private def a2 : Fin 33 → ZMod 101 := ![31,63,3,31,14,28,17,34,35,56,11,44,26,74,47,87,56,18,36,43,39,78,9,65,78,1,2,4,16,37,4,39,24]
private def a3 : Fin 33 → ZMod 101 := ![31,48,2,49,75,23,92,74,60,36,7,63,57,44,31,77,36,20,60,35,27,81,22,68,12,1,3,9,81,30,35,0,60]
private def a4 : Fin 33 → ZMod 101 := ![41,34,10,75,17,68,44,75,89,62,46,29,99,14,56,88,81,100,97,37,80,17,70,30,94,1,4,16,54,52,35,0,96]
private def a5 : Fin 33 → ZMod 101 := ![20,86,55,99,42,8,18,90,28,0,0,0,0,0,0,0,0,18,90,28,0,0,0,0,0,1,5,25,19,97,52,0,0]
private def a6 : Fin 33 → ZMod 101 := ![93,75,7,88,41,44,63,75,74,97,77,45,45,79,70,96,96,17,1,36,18,7,50,50,59,1,6,36,84,84,87,30,59]
private def a7 : Fin 33 → ZMod 101 := ![79,11,85,66,25,74,59,9,37,28,95,9,35,69,79,33,61,82,69,48,91,31,4,38,40,1,7,49,78,34,73,53,8]
private def a8 : Fin 33 → ZMod 101 := ![81,99,73,63,10,80,71,63,93,77,10,34,28,53,20,68,56,61,84,23,62,92,30,96,57,1,8,64,56,58,66,19,37]
private def a9 : Fin 33 → ZMod 101 := ![34,35,27,53,54,82,83,40,8,24,14,23,17,4,36,88,87,91,11,83,46,10,2,41,4,1,9,81,97,19,93,31,23]
private def a10 : Fin 33 → ZMod 101 := ![79,7,62,84,94,31,34,37,64,54,35,66,48,87,62,39,10,31,7,94,24,38,63,55,26,1,10,100,1,65,95,1,64]
private def a11 : Fin 33 → ZMod 101 := ![37,26,42,41,49,34,26,84,64,54,89,63,29,82,94,62,59,7,77,25,61,65,88,87,51,1,11,20,97,19,39,64,87]
private def a12 : Fin 33 → ZMod 101 := ![23,63,39,12,18,14,34,4,71,83,87,4,36,16,91,75,69,24,86,62,36,28,93,29,34,1,12,43,31,77,45,39,6]
private def a13 : Fin 33 → ZMod 101 := ![41,21,12,25,21,71,86,7,72,93,98,99,49,6,78,52,39,37,77,85,79,17,45,59,8,1,13,68,79,34,32,95,92]
private def a14 : Fin 33 → ZMod 101 := ![56,10,15,47,71,85,94,3,83,67,29,28,28,82,37,81,81,14,95,36,53,35,93,93,70,1,14,95,36,36,89,93,11]
private def a15 : Fin 33 → ZMod 101 := ![50,98,15,79,46,84,5,75,8,77,44,2,10,33,91,73,62,22,27,15,13,94,41,3,78,1,15,23,24,19,90,31,30]
private def a16 : Fin 33 → ZMod 101 := ![76,61,54,22,85,47,30,76,64,8,27,44,84,98,53,34,19,100,85,45,85,47,13,34,71,1,16,54,88,67,30,99,19]
private def a17 : Fin 33 → ZMod 101 := ![57,19,72,32,31,22,0,0,0,63,61,55,23,25,21,9,46,29,89,67,59,94,98,52,0,1,17,87,95,3,0,47,87]
private def a18 : Fin 33 → ZMod 101 := ![21,55,16,66,91,22,58,34,7,48,56,65,53,62,5,4,39,48,56,65,20,57,86,81,65,1,18,21,37,83,8,45,89]
private def a19 : Fin 33 → ZMod 101 := ![38,79,55,21,34,40,35,59,89,90,94,99,79,44,28,8,88,8,51,29,15,83,67,30,69,1,19,58,31,38,47,52,16]
private def a20 : Fin 33 → ZMod 101 := ![19,91,79,67,29,75,87,23,9,6,19,25,38,86,3,89,6,20,97,16,81,4,85,8,40,1,20,97,16,93,61,91,100]
private def a21 : Fin 33 → ZMod 101 := ![95,44,76,96,46,57,46,57,89,10,8,94,71,35,28,26,97,56,65,82,21,37,56,38,92,1,21,37,56,38,92,11,70]
private def a22 : Fin 33 → ZMod 101 := ![25,3,40,37,24,23,1,22,43,0,0,0,0,0,0,0,0,61,29,98,0,0,0,0,0,1,22,80,37,22,43,78,0]
private def a23 : Fin 33 → ZMod 101 := ![5,68,97,58,84,13,11,51,12,6,37,80,47,57,99,53,93,63,35,32,59,44,46,75,77,1,23,24,71,96,42,90,16]
private def a24 : Fin 33 → ZMod 101 := ![35,45,45,39,0,0,29,90,27,20,76,43,64,28,66,40,29,9,14,85,21,100,30,47,0,1,24,71,92,97,0,8,24]
private def a25 : Fin 33 → ZMod 101 := ![69,80,51,43,59,61,3,75,11,98,26,90,56,54,37,97,2,49,13,45,81,5,95,3,56,1,25,19,58,72,31,76,76]
private def a26 : Fin 33 → ZMod 101 := ![6,71,18,92,20,15,77,83,53,99,49,97,74,14,61,28,88,63,22,25,66,100,31,83,21,1,26,70,52,48,45,66,19]
private def a27 : Fin 33 → ZMod 101 := ![17,42,7,10,41,97,55,71,47,1,27,89,26,64,11,40,48,51,64,95,1,27,89,26,41,1,27,22,80,96,97,90,62]
private def a28 : Fin 33 → ZMod 101 := ![8,85,11,62,80,18,69,13,92,34,43,79,51,76,7,34,13,88,40,50,63,47,84,44,55,1,28,77,71,42,2,14,72]
private def a29 : Fin 33 → ZMod 101 := ![77,60,26,70,45,93,31,91,74,0,0,0,0,52,94,72,27,26,47,36,3,87,43,54,37,1,29,33,79,17,21,19,85]
private def a30 : Fin 33 → ZMod 101 := ![0,97,57,75,93,63,94,93,72,0,0,0,0,0,0,0,0,63,72,59,0,0,0,0,0,1,30,92,81,29,77,30,0]
private def a31 : Fin 33 → ZMod 101 := ![60,68,10,95,94,86,41,59,38,34,44,66,64,14,30,45,62,82,17,76,15,61,41,52,67,1,31,52,78,94,24,63,12]
private def a32 : Fin 33 → ZMod 101 := ![54,49,42,84,59,70,35,9,25,48,21,92,90,86,25,47,35,17,39,41,5,59,18,22,2,1,32,14,95,60,33,97,71]
private def a : M := ![a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22,a23,a24,a25,a26,a27,a28,a29,a30,a31,a32]
private def b0 : Fin 33 → ZMod 101 := ![46,6,26,65,51,42,74,18,53,5,29,63,82,52,75,21,87,41,8,41,4,61,10,0,84,23,82,58,61,31,25,7,83]
private def b1 : Fin 33 → ZMod 101 := ![16,80,85,24,93,36,30,17,72,85,34,69,89,38,59,8,93,17,16,58,1,15,90,42,81,52,10,42,25,46,51,65,77]
private def b2 : Fin 33 → ZMod 101 := ![44,49,99,68,25,47,28,43,61,72,13,19,96,85,72,4,97,89,2,99,33,29,85,25,99,11,41,59,55,95,71,88,15]
private def b3 : Fin 33 → ZMod 101 := ![88,81,50,7,43,78,20,68,41,74,28,74,47,1,70,99,78,28,39,98,78,20,25,98,7,80,51,86,22,6,66,0,66]
private def b4 : Fin 33 → ZMod 101 := ![7,34,7,34,79,51,68,4,63,48,89,66,90,3,57,1,91,27,70,99,15,95,73,65,49,0,51,0,31,99,54,59,37]
private def b5 : Fin 33 → ZMod 101 := ![40,52,49,41,85,18,19,67,16,70,71,15,25,17,72,49,81,73,76,37,53,4,2,20,22,9,12,65,3,32,66,28,24]
private def b6 : Fin 33 → ZMod 101 := ![77,20,37,39,54,49,93,1,55,51,69,7,99,87,24,52,86,59,47,18,27,77,76,82,92,61,53,74,9,30,48,69,96]
private def b7 : Fin 33 → ZMod 101 := ![46,22,15,7,28,66,39,74,65,3,1,48,66,1,60,80,82,37,70,84,16,91,50,92,31,67,68,18,42,14,70,25,37]
private def b8 : Fin 33 → ZMod 101 := ![50,19,60,88,60,30,88,74,27,35,40,74,76,54,90,4,14,19,76,29,5,14,54,84,95,81,9,96,37,8,52,80,95]
private def b9 : Fin 33 → ZMod 101 := ![6,83,64,86,93,45,5,57,80,4,72,60,26,7,61,94,25,44,54,17,29,19,45,54,15,0,35,90,4,34,8,48,50]
private def b10 : Fin 33 → ZMod 101 := ![62,11,40,26,75,19,8,43,97,24,69,88,83,69,43,84,61,77,85,76,6,56,24,25,75,48,11,9,32,77,42,17,54]
private def b11 : Fin 33 → ZMod 101 := ![73,80,22,87,95,11,6,11,12,98,24,6,30,86,37,94,69,82,50,68,99,77,44,32,68,84,38,15,70,44,32,1,72]
private def b12 : Fin 33 → ZMod 101 := ![65,22,24,33,61,13,46,73,9,35,43,43,70,17,21,14,51,75,27,5,5,6,23,76,42,20,4,8,49,25,55,16,35]
private def b13 : Fin 33 → ZMod 101 := ![79,59,43,21,60,51,78,82,46,65,78,92,5,1,30,40,62,51,48,31,27,17,21,93,82,66,61,2,28,27,38,39,93]
private def b14 : Fin 33 → ZMod 101 := ![71,86,47,100,39,19,96,67,0,84,81,11,41,3,57,61,41,25,29,25,77,84,28,34,72,11,36,30,8,58,28,86,81]
private def b15 : Fin 33 → ZMod 101 := ![7,61,10,78,23,42,87,30,58,28,95,31,37,3,54,50,4,83,95,55,31,86,90,29,62,56,60,77,85,69,80,12,49]
private def b16 : Fin 33 → ZMod 101 := ![86,52,32,76,67,36,58,29,25,71,82,46,77,97,11,51,15,11,11,14,24,45,20,73,8,65,76,79,60,25,28,78,88]
private def b17 : Fin 33 → ZMod 101 := ![20,29,78,18,57,94,82,10,88,1,22,98,23,61,90,13,28,60,18,98,11,43,69,7,34,9,43,6,84,38,18,47,17]
private def b18 : Fin 33 → ZMod 101 := ![37,68,84,83,45,23,38,10,43,62,82,85,78,58,58,0,87,84,19,7,59,81,92,41,25,42,43,64,17,53,14,66,69]
private def b19 : Fin 33 → ZMod 101 := ![30,14,15,44,29,44,46,44,31,53,37,26,60,74,86,83,70,64,76,40,29,62,41,91,53,10,58,89,80,33,82,42,81]
private def b20 : Fin 33 → ZMod 101 := ![55,13,45,68,14,9,62,84,38,37,0,24,2,22,26,57,29,50,6,44,96,21,56,27,52,59,2,87,13,82,27,17,89]
private def b21 : Fin 33 → ZMod 101 := ![15,95,72,9,34,52,46,32,28,68,2,17,54,51,4,62,99,78,19,56,43,37,100,59,84,87,7,73,99,52,43,5,34]
private def b22 : Fin 33 → ZMod 101 := ![91,93,100,83,13,42,4,13,75,33,65,37,100,49,59,22,12,90,36,75,26,45,44,79,6,32,50,99,36,21,48,73,66]
private def b23 : Fin 33 → ZMod 101 := ![50,39,10,87,80,6,55,33,28,14,84,0,100,69,46,70,67,2,64,16,23,52,77,55,46,53,63,76,48,42,56,39,66]
private def b24 : Fin 33 → ZMod 101 := ![6,2,57,88,98,10,85,0,97,8,37,67,68,92,68,0,77,67,66,89,76,47,45,12,79,41,65,56,53,87,4,90,81]
private def b25 : Fin 33 → ZMod 101 := ![1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def b26 : Fin 33 → ZMod 101 := ![25,32,55,71,100,57,64,91,81,10,50,56,28,20,49,34,19,30,83,19,37,63,87,61,27,78,7,33,72,77,71,89,41]
private def b27 : Fin 33 → ZMod 101 := ![73,15,50,38,19,58,60,26,65,78,4,16,13,1,79,64,16,7,86,68,32,45,66,81,49,26,59,19,15,11,63,84,28]
private def b28 : Fin 33 → ZMod 101 := ![5,27,85,10,12,17,94,5,54,2,16,72,23,52,73,5,22,25,12,45,3,66,74,73,79,48,37,45,37,99,49,36,11]
private def b29 : Fin 33 → ZMod 101 := ![48,55,95,67,92,22,79,83,60,23,11,85,86,19,74,96,59,79,36,25,24,42,3,11,12,19,13,65,95,8,98,49,84]
private def b30 : Fin 33 → ZMod 101 := ![80,39,29,55,40,3,77,54,77,36,73,94,97,19,77,58,10,44,6,53,74,47,62,13,18,77,19,90,29,57,59,66,85]
private def b31 : Fin 33 → ZMod 101 := ![65,61,66,91,84,1,92,60,86,38,35,22,19,94,50,45,8,42,29,67,5,46,38,75,21,26,96,85,62,28,13,53,13]
private def b32 : Fin 33 → ZMod 101 := ![85,7,43,75,37,15,84,92,66,26,21,59,23,19,68,80,16,80,68,19,23,59,21,26,66,92,84,15,37,75,43,7,85]
private def b : M := ![b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29,b30,b31,b32]
private theorem j0 : ∀ j, twinJac true (ZMod 101) 0 j = a 0 j := by decide +kernel
private theorem j1 : ∀ j, twinJac true (ZMod 101) 1 j = a 1 j := by decide +kernel
private theorem j2 : ∀ j, twinJac true (ZMod 101) 2 j = a 2 j := by decide +kernel
private theorem j3 : ∀ j, twinJac true (ZMod 101) 3 j = a 3 j := by decide +kernel
private theorem j4 : ∀ j, twinJac true (ZMod 101) 4 j = a 4 j := by decide +kernel
private theorem j5 : ∀ j, twinJac true (ZMod 101) 5 j = a 5 j := by decide +kernel
private theorem j6 : ∀ j, twinJac true (ZMod 101) 6 j = a 6 j := by decide +kernel
private theorem j7 : ∀ j, twinJac true (ZMod 101) 7 j = a 7 j := by decide +kernel
private theorem j8 : ∀ j, twinJac true (ZMod 101) 8 j = a 8 j := by decide +kernel
private theorem j9 : ∀ j, twinJac true (ZMod 101) 9 j = a 9 j := by decide +kernel
private theorem j10 : ∀ j, twinJac true (ZMod 101) 10 j = a 10 j := by decide +kernel
private theorem j11 : ∀ j, twinJac true (ZMod 101) 11 j = a 11 j := by decide +kernel
private theorem j12 : ∀ j, twinJac true (ZMod 101) 12 j = a 12 j := by decide +kernel
private theorem j13 : ∀ j, twinJac true (ZMod 101) 13 j = a 13 j := by decide +kernel
private theorem j14 : ∀ j, twinJac true (ZMod 101) 14 j = a 14 j := by decide +kernel
private theorem j15 : ∀ j, twinJac true (ZMod 101) 15 j = a 15 j := by decide +kernel
private theorem j16 : ∀ j, twinJac true (ZMod 101) 16 j = a 16 j := by decide +kernel
private theorem j17 : ∀ j, twinJac true (ZMod 101) 17 j = a 17 j := by decide +kernel
private theorem j18 : ∀ j, twinJac true (ZMod 101) 18 j = a 18 j := by decide +kernel
private theorem j19 : ∀ j, twinJac true (ZMod 101) 19 j = a 19 j := by decide +kernel
private theorem j20 : ∀ j, twinJac true (ZMod 101) 20 j = a 20 j := by decide +kernel
private theorem j21 : ∀ j, twinJac true (ZMod 101) 21 j = a 21 j := by decide +kernel
private theorem j22 : ∀ j, twinJac true (ZMod 101) 22 j = a 22 j := by decide +kernel
private theorem j23 : ∀ j, twinJac true (ZMod 101) 23 j = a 23 j := by decide +kernel
private theorem j24 : ∀ j, twinJac true (ZMod 101) 24 j = a 24 j := by decide +kernel
private theorem j25 : ∀ j, twinJac true (ZMod 101) 25 j = a 25 j := by decide +kernel
private theorem j26 : ∀ j, twinJac true (ZMod 101) 26 j = a 26 j := by decide +kernel
private theorem j27 : ∀ j, twinJac true (ZMod 101) 27 j = a 27 j := by decide +kernel
private theorem j28 : ∀ j, twinJac true (ZMod 101) 28 j = a 28 j := by decide +kernel
private theorem j29 : ∀ j, twinJac true (ZMod 101) 29 j = a 29 j := by decide +kernel
private theorem j30 : ∀ j, twinJac true (ZMod 101) 30 j = a 30 j := by decide +kernel
private theorem j31 : ∀ j, twinJac true (ZMod 101) 31 j = a 31 j := by decide +kernel
private theorem j32 : ∀ j, twinJac true (ZMod 101) 32 j = a 32 j := by decide +kernel
private theorem jall : twinJac true (ZMod 101) = a := by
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
theorem unit : IsUnit (twinJac true (ZMod 101)).det := by
  rw [jall]
  refine isUnit_iff_exists_inv.mpr ⟨b.det, ?_⟩
  rw [← Matrix.det_mul,pall,Matrix.det_one]
end MultiplicationBudget.Product24Twins.Conjugate
