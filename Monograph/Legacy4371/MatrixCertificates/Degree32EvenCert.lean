module

public import MatrixCertificates.Degree32EvenChart

@[expose] public section

/-! A right inverse modulo 101 for the sampled seventeen-by-seventeen
Jacobian. Both products and the agreement with the jet circuit are checked
by kernel reduction, with each row checked independently. -/
namespace MultiplicationBudget.Even32
set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0
private abbrev M := Matrix (Fin 17) (Fin 17) (ZMod 101)
private def a0 : Fin 17 → ZMod 101 := ![64,0,0,0,0,0,0,0,0,0,69,0,0,93,0,0,47]
private def a1 : Fin 17 → ZMod 101 := ![38,38,38,38,29,31,31,10,10,10,26,26,26,98,98,98,48]
private def a2 : Fin 17 → ZMod 101 := ![64,27,54,7,87,91,96,78,39,70,77,53,5,24,48,96,34]
private def a3 : Fin 17 → ZMod 101 := ![46,37,10,30,65,36,12,89,97,66,64,91,71,82,44,31,63]
private def a4 : Fin 17 → ZMod 101 := ![32,27,7,28,28,80,20,92,23,31,54,14,56,96,81,21,14]
private def a5 : Fin 17 → ZMod 101 := ![25,24,19,95,18,58,52,38,48,50,39,94,66,53,63,12,78]
private def a6 : Fin 17 → ZMod 101 := ![14,84,100,95,98,53,93,100,84,14,15,90,35,60,57,39,41]
private def a7 : Fin 17 → ZMod 101 := ![48,33,29,1,95,74,25,67,24,90,15,4,28,11,77,34,17]
private def a8 : Fin 17 → ZMod 101 := ![74,87,90,13,32,81,48,61,96,12,7,56,44,75,95,53,72]
private def a9 : Fin 17 → ZMod 101 := ![23,5,45,1,0,0,0,0,0,0,0,0,0,86,67,98,0]
private def a10 : Fin 17 → ZMod 101 := ![29,88,72,13,19,17,32,59,16,42,89,82,12,57,65,44,48]
private def a11 : Fin 17 → ZMod 101 := ![67,30,27,95,30,92,91,82,35,95,0,0,0,0,0,0,0]
private def a12 : Fin 17 → ZMod 101 := ![52,18,14,67,47,20,69,13,60,5,60,13,55,62,37,40,24]
private def a13 : Fin 17 → ZMod 101 := ![42,41,28,61,24,39,3,39,3,8,84,82,56,68,76,79,84]
private def a14 : Fin 17 → ZMod 101 := ![65,1,14,95,85,6,87,48,90,93,16,22,5,87,6,84,33]
private def a15 : Fin 17 → ZMod 101 := ![0,0,0,0,86,2,54,52,91,33,96,26,87,1,15,23,38]
private def a16 : Fin 17 → ZMod 101 := ![28,44,98,53,91,17,20,74,93,50,31,92,58,97,37,87,25]
private def a : M := ![a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16]
private def b0 : Fin 17 → ZMod 101 := ![98,82,10,33,74,99,91,79,69,31,41,76,95,71,87,59,59]
private def b1 : Fin 17 → ZMod 101 := ![21,17,23,59,88,98,54,3,55,35,68,27,49,2,85,43,95]
private def b2 : Fin 17 → ZMod 101 := ![15,100,26,92,21,17,20,8,71,70,51,79,82,49,47,77,26]
private def b3 : Fin 17 → ZMod 101 := ![92,62,28,82,53,65,46,80,42,88,100,97,24,55,61,47,24]
private def b4 : Fin 17 → ZMod 101 := ![22,53,40,11,91,42,61,58,92,55,75,15,95,89,36,36,83]
private def b5 : Fin 17 → ZMod 101 := ![95,86,17,64,49,39,67,79,39,60,16,95,74,65,70,14,27]
private def b6 : Fin 17 → ZMod 101 := ![42,80,46,84,15,13,73,18,33,18,36,22,52,24,68,30,74]
private def b7 : Fin 17 → ZMod 101 := ![56,7,41,93,19,47,7,57,3,64,45,6,29,32,94,22,34]
private def b8 : Fin 17 → ZMod 101 := ![80,44,46,73,2,42,35,10,17,80,6,56,3,61,68,66,92]
private def b9 : Fin 17 → ZMod 101 := ![15,94,47,20,84,15,80,14,59,73,84,82,19,49,59,49,89]
private def b10 : Fin 17 → ZMod 101 := ![38,62,16,29,70,19,4,69,99,51,15,79,98,85,36,77,62]
private def b11 : Fin 17 → ZMod 101 := ![74,97,76,50,68,1,47,47,98,60,94,20,61,68,83,58,8]
private def b12 : Fin 17 → ZMod 101 := ![77,14,4,42,85,89,88,74,16,76,17,74,68,41,22,40,82]
private def b13 : Fin 17 → ZMod 101 := ![62,32,8,17,56,78,30,75,5,66,91,58,11,97,39,91,96]
private def b14 : Fin 17 → ZMod 101 := ![12,36,25,93,53,18,63,28,45,100,37,8,4,30,28,8,51]
private def b15 : Fin 17 → ZMod 101 := ![91,61,90,81,65,100,37,65,20,80,15,84,96,72,79,38,18]
private def b16 : Fin 17 → ZMod 101 := ![4,37,76,83,8,1,15,94,71,94,15,1,8,83,76,37,4]
private def b : M := ![b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16]
private theorem ca0 : ∀ j, jac (ZMod 101) 0 j = a 0 j := by decide +kernel
private theorem cb0 : ∀ j, (a*b) 0 j = (1:M) 0 j := by decide +kernel
private theorem ca1 : ∀ j, jac (ZMod 101) 1 j = a 1 j := by decide +kernel
private theorem cb1 : ∀ j, (a*b) 1 j = (1:M) 1 j := by decide +kernel
private theorem ca2 : ∀ j, jac (ZMod 101) 2 j = a 2 j := by decide +kernel
private theorem cb2 : ∀ j, (a*b) 2 j = (1:M) 2 j := by decide +kernel
private theorem ca3 : ∀ j, jac (ZMod 101) 3 j = a 3 j := by decide +kernel
private theorem cb3 : ∀ j, (a*b) 3 j = (1:M) 3 j := by decide +kernel
private theorem ca4 : ∀ j, jac (ZMod 101) 4 j = a 4 j := by decide +kernel
private theorem cb4 : ∀ j, (a*b) 4 j = (1:M) 4 j := by decide +kernel
private theorem ca5 : ∀ j, jac (ZMod 101) 5 j = a 5 j := by decide +kernel
private theorem cb5 : ∀ j, (a*b) 5 j = (1:M) 5 j := by decide +kernel
private theorem ca6 : ∀ j, jac (ZMod 101) 6 j = a 6 j := by decide +kernel
private theorem cb6 : ∀ j, (a*b) 6 j = (1:M) 6 j := by decide +kernel
private theorem ca7 : ∀ j, jac (ZMod 101) 7 j = a 7 j := by decide +kernel
private theorem cb7 : ∀ j, (a*b) 7 j = (1:M) 7 j := by decide +kernel
private theorem ca8 : ∀ j, jac (ZMod 101) 8 j = a 8 j := by decide +kernel
private theorem cb8 : ∀ j, (a*b) 8 j = (1:M) 8 j := by decide +kernel
private theorem ca9 : ∀ j, jac (ZMod 101) 9 j = a 9 j := by decide +kernel
private theorem cb9 : ∀ j, (a*b) 9 j = (1:M) 9 j := by decide +kernel
private theorem ca10 : ∀ j, jac (ZMod 101) 10 j = a 10 j := by decide +kernel
private theorem cb10 : ∀ j, (a*b) 10 j = (1:M) 10 j := by decide +kernel
private theorem ca11 : ∀ j, jac (ZMod 101) 11 j = a 11 j := by decide +kernel
private theorem cb11 : ∀ j, (a*b) 11 j = (1:M) 11 j := by decide +kernel
private theorem ca12 : ∀ j, jac (ZMod 101) 12 j = a 12 j := by decide +kernel
private theorem cb12 : ∀ j, (a*b) 12 j = (1:M) 12 j := by decide +kernel
private theorem ca13 : ∀ j, jac (ZMod 101) 13 j = a 13 j := by decide +kernel
private theorem cb13 : ∀ j, (a*b) 13 j = (1:M) 13 j := by decide +kernel
private theorem ca14 : ∀ j, jac (ZMod 101) 14 j = a 14 j := by decide +kernel
private theorem cb14 : ∀ j, (a*b) 14 j = (1:M) 14 j := by decide +kernel
private theorem ca15 : ∀ j, jac (ZMod 101) 15 j = a 15 j := by decide +kernel
private theorem cb15 : ∀ j, (a*b) 15 j = (1:M) 15 j := by decide +kernel
private theorem ca16 : ∀ j, jac (ZMod 101) 16 j = a 16 j := by decide +kernel
private theorem cb16 : ∀ j, (a*b) 16 j = (1:M) 16 j := by decide +kernel
private theorem ca_all : jac (ZMod 101) = a := by
  ext i j
  fin_cases i
  · exact ca0 j
  · exact ca1 j
  · exact ca2 j
  · exact ca3 j
  · exact ca4 j
  · exact ca5 j
  · exact ca6 j
  · exact ca7 j
  · exact ca8 j
  · exact ca9 j
  · exact ca10 j
  · exact ca11 j
  · exact ca12 j
  · exact ca13 j
  · exact ca14 j
  · exact ca15 j
  · exact ca16 j
private theorem cb_all : a*b = 1 := by
  ext i j
  fin_cases i
  · exact cb0 j
  · exact cb1 j
  · exact cb2 j
  · exact cb3 j
  · exact cb4 j
  · exact cb5 j
  · exact cb6 j
  · exact cb7 j
  · exact cb8 j
  · exact cb9 j
  · exact cb10 j
  · exact cb11 j
  · exact cb12 j
  · exact cb13 j
  · exact cb14 j
  · exact cb15 j
  · exact cb16 j
theorem jac_unit : IsUnit (jac (ZMod 101)).det := by
  rw [ca_all]
  refine isUnit_iff_exists_inv.mpr ⟨b.det, ?_⟩
  rw [← Matrix.det_mul,cb_all,Matrix.det_one]
end MultiplicationBudget.Even32
