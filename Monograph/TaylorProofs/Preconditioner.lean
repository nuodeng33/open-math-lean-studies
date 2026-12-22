module

public import MatrixCertificates.Taylor32Data
public import MatrixCertificates.Degree32RankWitness

/-! Triangular factors for the integer numerator of the preconditioner modulo 101. -/
@[expose] public section
namespace MultiplicationBudget.Taylor32.Paper
open Polynomial Filter Topology MatrixCertificates.Dyadic MultiplicationBudget.Cubic32
open scoped Matrix
set_option maxRecDepth 48000
set_option maxHeartbeats 2000000

set_option maxHeartbeats 0
set_option maxRecDepth 90000
set_option Elab.async false

abbrev F101 := ZMod 101
abbrev Mat := Matrix (Fin 33) (Fin 33) F101

def numerator : Matrix (Fin 33) (Fin 33) ℤ := Matrix.of r

def numerator101 : Mat := (Int.castRingHom F101).mapMatrix numerator

private def perm : Equiv.Perm (Fin 33) :=
  Equiv.swap 0 25 *
  Equiv.swap 1 26 *
  Equiv.swap 2 27 *
  Equiv.swap 4 28

private lemma perm_sign : Equiv.Perm.sign perm = 1 := by
  simp only [perm,map_mul,Equiv.Perm.sign_swap (show (0:Fin 33) ≠ 25 by decide),
    Equiv.Perm.sign_swap (show (1:Fin 33) ≠ 26 by decide),
    Equiv.Perm.sign_swap (show (2:Fin 33) ≠ 27 by decide),
    Equiv.Perm.sign_swap (show (4:Fin 33) ≠ 28 by decide)]
  norm_num

private def lData0 : Fin 33 → F101 := ![1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lData1 : Fin 33 → F101 := ![0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lData2 : Fin 33 → F101 := ![0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lData3 : Fin 33 → F101 := ![0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lData4 : Fin 33 → F101 := ![0,0,0,70,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lData5 : Fin 33 → F101 := ![0,0,0,67,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lData6 : Fin 33 → F101 := ![0,0,0,58,0,31,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lData7 : Fin 33 → F101 := ![0,0,0,20,0,35,52,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lData8 : Fin 33 → F101 := ![0,0,0,98,0,26,52,50,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lData9 : Fin 33 → F101 := ![0,0,0,76,0,44,94,48,90,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lData10 : Fin 33 → F101 := ![0,0,0,5,0,81,2,76,12,62,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lData11 : Fin 33 → F101 := ![0,0,0,26,0,79,84,0,98,59,99,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lData12 : Fin 33 → F101 := ![0,0,0,75,0,47,48,86,55,63,71,50,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lData13 : Fin 33 → F101 := ![0,0,0,73,0,39,57,79,52,62,21,3,92,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lData14 : Fin 33 → F101 := ![0,0,0,57,0,81,31,83,27,38,16,26,97,9,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lData15 : Fin 33 → F101 := ![0,0,0,44,0,56,24,43,58,56,99,85,24,71,15,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lData16 : Fin 33 → F101 := ![0,0,0,88,0,22,82,98,38,78,2,37,18,81,71,4,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lData17 : Fin 33 → F101 := ![0,0,0,61,0,0,16,64,63,10,68,7,45,67,0,57,18,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lData18 : Fin 33 → F101 := ![0,0,0,36,0,21,2,0,39,93,62,73,37,0,48,49,83,17,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lData19 : Fin 33 → F101 := ![0,0,0,80,0,48,39,62,76,34,33,95,88,49,16,13,53,34,14,1,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lData20 : Fin 33 → F101 := ![0,0,0,45,0,52,76,34,88,92,13,56,19,66,54,76,93,8,47,62,1,0,0,0,0,0,0,0,0,0,0,0,0]
private def lData21 : Fin 33 → F101 := ![0,0,0,80,0,57,77,65,57,78,78,96,19,98,59,2,15,61,35,98,95,1,0,0,0,0,0,0,0,0,0,0,0]
private def lData22 : Fin 33 → F101 := ![0,0,0,99,0,5,64,39,55,51,89,72,73,19,18,44,8,88,85,9,33,22,1,0,0,0,0,0,0,0,0,0,0]
private def lData23 : Fin 33 → F101 := ![0,0,0,29,0,56,27,82,90,17,26,3,9,18,18,6,87,91,52,74,24,11,85,1,0,0,0,0,0,0,0,0,0]
private def lData24 : Fin 33 → F101 := ![0,0,0,79,0,23,68,63,70,11,86,75,32,14,82,45,20,83,20,85,95,92,62,90,1,0,0,0,0,0,0,0,0]
private def lData25 : Fin 33 → F101 := ![0,0,0,88,0,70,65,19,85,73,87,82,8,31,93,16,80,26,39,95,79,13,14,15,72,1,0,0,0,0,0,0,0]
private def lData26 : Fin 33 → F101 := ![0,0,0,65,0,47,42,82,43,95,58,58,24,0,27,66,38,54,5,73,33,9,57,98,29,29,1,0,0,0,0,0,0]
private def lData27 : Fin 33 → F101 := ![0,0,0,40,0,21,2,2,30,35,100,100,72,70,61,81,37,83,11,74,83,7,95,9,40,28,9,1,0,0,0,0,0]
private def lData28 : Fin 33 → F101 := ![0,0,0,44,0,27,64,63,26,95,56,25,89,69,70,76,66,64,2,17,95,13,81,57,33,9,88,5,1,0,0,0,0]
private def lData29 : Fin 33 → F101 := ![0,0,0,77,0,74,15,94,67,31,45,76,5,35,84,72,15,23,71,93,2,6,94,42,79,59,79,70,28,1,0,0,0]
private def lData30 : Fin 33 → F101 := ![0,0,0,35,0,51,10,95,16,79,74,77,84,0,30,78,14,63,80,74,97,100,23,80,20,0,82,3,70,80,1,0,0]
private def lData31 : Fin 33 → F101 := ![0,0,0,86,0,87,41,66,45,74,12,100,91,93,13,48,64,1,69,83,100,20,98,82,10,23,49,0,74,69,53,1,0]
private def lData32 : Fin 33 → F101 := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1]

private def lData : Mat := ![lData0,lData1,lData2,lData3,lData4,lData5,lData6,lData7,lData8,lData9,lData10,lData11,lData12,lData13,lData14,lData15,lData16,lData17,lData18,lData19,lData20,lData21,lData22,lData23,lData24,lData25,lData26,lData27,lData28,lData29,lData30,lData31,lData32]

private def uData0 : Fin 33 → F101 := ![84,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def uData1 : Fin 33 → F101 := ![0,84,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def uData2 : Fin 33 → F101 := ![0,0,84,69,0,31,44,22,18,51,66,16,57,60,14,67,58,61,53,64,23,34,51,16,20,22,74,44,5,30,24,100,87]
private def uData3 : Fin 33 → F101 := ![0,0,0,76,0,69,32,25,99,74,69,6,2,38,97,14,55,52,78,2,76,48,19,19,53,35,64,43,63,65,13,27,78]
private def uData4 : Fin 33 → F101 := ![0,0,0,0,84,3,36,19,5,95,99,10,29,34,41,38,40,5,66,94,67,54,44,71,34,37,87,95,61,96,50,64,14]
private def uData5 : Fin 33 → F101 := ![0,0,0,0,0,55,33,46,92,3,70,56,57,61,55,64,38,77,90,95,31,77,34,15,23,58,32,25,44,93,30,13,73]
private def uData6 : Fin 33 → F101 := ![0,0,0,0,0,0,79,33,88,38,90,73,96,37,22,30,26,94,80,4,82,62,59,37,72,66,98,17,47,39,68,15,78]
private def uData7 : Fin 33 → F101 := ![0,0,0,0,0,0,0,47,6,62,28,40,59,7,95,52,34,33,44,73,48,2,59,91,90,54,10,67,59,22,65,81,84]
private def uData8 : Fin 33 → F101 := ![0,0,0,0,0,0,0,0,47,65,30,95,47,8,24,24,60,1,12,47,15,94,42,62,54,24,9,24,71,91,16,98,66]
private def uData9 : Fin 33 → F101 := ![0,0,0,0,0,0,0,0,0,72,72,65,55,4,5,21,1,78,61,12,66,73,84,69,49,90,98,97,34,43,67,71,69]
private def uData10 : Fin 33 → F101 := ![0,0,0,0,0,0,0,0,0,0,77,65,11,91,96,45,21,59,82,47,98,27,66,51,63,52,15,43,45,61,52,78,84]
private def uData11 : Fin 33 → F101 := ![0,0,0,0,0,0,0,0,0,0,0,33,39,89,92,60,36,63,19,86,100,79,39,90,15,28,71,98,63,11,18,75,39]
private def uData12 : Fin 33 → F101 := ![0,0,0,0,0,0,0,0,0,0,0,0,74,44,99,3,65,83,87,42,54,31,73,71,100,2,7,79,11,93,36,88,45]
private def uData13 : Fin 33 → F101 := ![0,0,0,0,0,0,0,0,0,0,0,0,0,19,68,60,69,65,29,5,51,25,78,91,5,22,71,70,93,57,37,16,33]
private def uData14 : Fin 33 → F101 := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,77,51,23,79,10,19,62,78,34,65,100,47,89,96,52,70,53,96,44]
private def uData15 : Fin 33 → F101 := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,36,51,59,73,90,35,1,21,32,98,74,58,60,71,19,79,35]
private def uData16 : Fin 33 → F101 := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,84,87,16,80,23,62,63,28,89,34,26,80,65,23,98,79,45]
private def uData17 : Fin 33 → F101 := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,83,38,5,21,40,5,57,68,42,16,88,27,43,77,20,30]
private def uData18 : Fin 33 → F101 := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,100,76,87,67,25,49,20,37,41,90,94,46,7,59,70]
private def uData19 : Fin 33 → F101 := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,7,7,98,100,47,18,99,41,18,3,18,3,3]
private def uData20 : Fin 33 → F101 := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,85,4,72,91,65,76,90,97,32,82,47,10,84]
private def uData21 : Fin 33 → F101 := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,69,31,21,68,23,96,7,35,5,46,79,50]
private def uData22 : Fin 33 → F101 := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,20,3,85,93,23,58,8,43,69,4,53]
private def uData23 : Fin 33 → F101 := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,63,91,57,62,55,41,87,72,41,56]
private def uData24 : Fin 33 → F101 := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,18,24,58,10,8,99,57,77,35]
private def uData25 : Fin 33 → F101 := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,83,81,34,22,58,32,57,77]
private def uData26 : Fin 33 → F101 := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,96,92,0,39,11,35,63]
private def uData27 : Fin 33 → F101 := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,18,8,35,90,35,84]
private def uData28 : Fin 33 → F101 := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,27,70,24,89,72]
private def uData29 : Fin 33 → F101 := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,57,8,50,48]
private def uData30 : Fin 33 → F101 := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,73,36,34]
private def uData31 : Fin 33 → F101 := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,46]
private def uData32 : Fin 33 → F101 := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,84]

private def uData : Mat := ![uData0,uData1,uData2,uData3,uData4,uData5,uData6,uData7,uData8,uData9,uData10,uData11,uData12,uData13,uData14,uData15,uData16,uData17,uData18,uData19,uData20,uData21,uData22,uData23,uData24,uData25,uData26,uData27,uData28,uData29,uData30,uData31,uData32]

private def lo : Mat := fun i j => if i < j then 0 else lData i j

private def hi : Mat := fun i j => if j < i then 0 else uData i j

private theorem lower : lo.IsLowerTriangular := by
  intro i j he
  exact ite_eq_left (show i < j from he)

private theorem upper : hi.IsUpperTriangular := by
  intro i j he
  exact ite_eq_left (show j < i from he)

private theorem row0 : ∀ j, (lo*hi) 0 j = numerator101 (perm 0) j := by decide +kernel
private theorem row1 : ∀ j, (lo*hi) 1 j = numerator101 (perm 1) j := by decide +kernel
private theorem row2 : ∀ j, (lo*hi) 2 j = numerator101 (perm 2) j := by decide +kernel
private theorem row3 : ∀ j, (lo*hi) 3 j = numerator101 (perm 3) j := by decide +kernel
private theorem row4 : ∀ j, (lo*hi) 4 j = numerator101 (perm 4) j := by decide +kernel
private theorem row5 : ∀ j, (lo*hi) 5 j = numerator101 (perm 5) j := by decide +kernel
private theorem row6 : ∀ j, (lo*hi) 6 j = numerator101 (perm 6) j := by decide +kernel
private theorem row7 : ∀ j, (lo*hi) 7 j = numerator101 (perm 7) j := by decide +kernel
private theorem row8 : ∀ j, (lo*hi) 8 j = numerator101 (perm 8) j := by decide +kernel
private theorem row9 : ∀ j, (lo*hi) 9 j = numerator101 (perm 9) j := by decide +kernel
private theorem row10 : ∀ j, (lo*hi) 10 j = numerator101 (perm 10) j := by decide +kernel
private theorem row11 : ∀ j, (lo*hi) 11 j = numerator101 (perm 11) j := by decide +kernel
private theorem row12 : ∀ j, (lo*hi) 12 j = numerator101 (perm 12) j := by decide +kernel
private theorem row13 : ∀ j, (lo*hi) 13 j = numerator101 (perm 13) j := by decide +kernel
private theorem row14 : ∀ j, (lo*hi) 14 j = numerator101 (perm 14) j := by decide +kernel
private theorem row15 : ∀ j, (lo*hi) 15 j = numerator101 (perm 15) j := by decide +kernel
private theorem row16 : ∀ j, (lo*hi) 16 j = numerator101 (perm 16) j := by decide +kernel
private theorem row17 : ∀ j, (lo*hi) 17 j = numerator101 (perm 17) j := by decide +kernel
private theorem row18 : ∀ j, (lo*hi) 18 j = numerator101 (perm 18) j := by decide +kernel
private theorem row19 : ∀ j, (lo*hi) 19 j = numerator101 (perm 19) j := by decide +kernel
private theorem row20 : ∀ j, (lo*hi) 20 j = numerator101 (perm 20) j := by decide +kernel
private theorem row21 : ∀ j, (lo*hi) 21 j = numerator101 (perm 21) j := by decide +kernel
private theorem row22 : ∀ j, (lo*hi) 22 j = numerator101 (perm 22) j := by decide +kernel
private theorem row23 : ∀ j, (lo*hi) 23 j = numerator101 (perm 23) j := by decide +kernel
private theorem row24 : ∀ j, (lo*hi) 24 j = numerator101 (perm 24) j := by decide +kernel
private theorem row25 : ∀ j, (lo*hi) 25 j = numerator101 (perm 25) j := by decide +kernel
private theorem row26 : ∀ j, (lo*hi) 26 j = numerator101 (perm 26) j := by decide +kernel
private theorem row27 : ∀ j, (lo*hi) 27 j = numerator101 (perm 27) j := by decide +kernel
private theorem row28 : ∀ j, (lo*hi) 28 j = numerator101 (perm 28) j := by decide +kernel
private theorem row29 : ∀ j, (lo*hi) 29 j = numerator101 (perm 29) j := by decide +kernel
private theorem row30 : ∀ j, (lo*hi) 30 j = numerator101 (perm 30) j := by decide +kernel
private theorem row31 : ∀ j, (lo*hi) 31 j = numerator101 (perm 31) j := by decide +kernel
private theorem row32 : ∀ j, (lo*hi) 32 j = numerator101 (perm 32) j := by decide +kernel

private theorem lu : lo * hi = numerator101.submatrix perm id := by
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

theorem preconditioner_det : numerator101.det = 55 := by
  have h := congrArg Matrix.det lu
  rw [Matrix.det_mul,Matrix.det_permute,perm_sign] at h
  simp only [Units.val_one,Int.cast_one,one_mul] at h
  rw [← h,Matrix.det_of_isLowerTriangular lo lower,Matrix.det_of_isUpperTriangular upper]
  decide +kernel

theorem residue : (numerator.det : F101) = 55 := by
  have h := preconditioner_det
  rw [numerator101,← RingHom.map_det] at h
  exact h

theorem nonsingular : IsUnit numerator101.det := by
  rw [preconditioner_det]
  exact ⟨⟨55,90,by decide +kernel,by decide +kernel⟩,rfl⟩

theorem nonzero : numerator.det ≠ 0 := by
  intro h
  have bad := residue
  rw [h,Int.cast_zero] at bad
  exact (by decide +kernel : (0 : F101) ≠ 55) bad

end MultiplicationBudget.Taylor32.Paper
