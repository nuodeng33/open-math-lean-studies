module

public import EvenAnchor.Entries

/-! A rational triangular certificate for the exact integer determinant. All rows and the permutation sign are checked. -/
@[expose] public section
namespace MultiplicationBudget.Even32.Manuscript
open Polynomial Filter Topology
open scoped Matrix
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
noncomputable section


set_option maxHeartbeats 0
set_option maxRecDepth 60000
set_option Elab.async false

abbrev M := Matrix (Fin 16) (Fin 16) ℚ

private def perm : Equiv.Perm (Fin 16) :=
  Equiv.swap 4 8 *
  Equiv.swap 5 9 *
  Equiv.swap 6 10 *
  Equiv.swap 7 11 *
  Equiv.swap 8 12 *
  Equiv.swap 9 13 *
  Equiv.swap 13 14 *
  Equiv.swap 14 15

private lemma perm_sign : Equiv.Perm.sign perm = 1 := by
  simp only [perm,map_mul,Equiv.Perm.sign_swap (show (4:Fin 16) ≠ 8 by decide),
    Equiv.Perm.sign_swap (show (5:Fin 16) ≠ 9 by decide),
    Equiv.Perm.sign_swap (show (6:Fin 16) ≠ 10 by decide),
    Equiv.Perm.sign_swap (show (7:Fin 16) ≠ 11 by decide),
    Equiv.Perm.sign_swap (show (8:Fin 16) ≠ 12 by decide),
    Equiv.Perm.sign_swap (show (9:Fin 16) ≠ 13 by decide),
    Equiv.Perm.sign_swap (show (13:Fin 16) ≠ 14 by decide),
    Equiv.Perm.sign_swap (show (14:Fin 16) ≠ 15 by decide)]
  norm_num

private def l0 : M := ![
  ![1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  ![-2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  ![2,-2,1,0,0,0,0,0,0,0,0,0,0,0,0,0],
  ![-1,2,-2,1,0,0,0,0,0,0,0,0,0,0,0,0],
  ![-1/16,1/2,-1,1,1,0,0,0,0,0,0,0,0,0,0,0],
  ![-1/8,-1/16,1/2,-1,1,1,0,0,0,0,0,0,0,0,0,0],
  ![1/8,-1/8,-1/16,1/2,1/2,1,1,0,0,0,0,0,0,0,0,0],
  ![-1/16,1/8,-1/8,-1/16,0,1/2,1,1,0,0,0,0,0,0,0,0],
  ![1/64,-1/16,1/8,-1/8,0,0,1/2,1,1,0,0,0,0,0,0,0],
  ![0,1/64,-1/16,1/8,0,0,0,1/2,1,1,0,0,0,0,0,0],
  ![-1,1,-1/4,-1,0,0,0,0,0,0,1,0,0,0,0,0],
  ![1/2,-1,1,-1/4,0,0,0,0,0,0,-8/25,1,0,0,0,0],
  ![-1/4,-1,2,-2,0,0,0,0,0,0,18/25,188/97,1,0,0,0],
  ![0,0,1/64,-1/16,0,0,0,0,1/2,1,12/25,42/97,-181/1952,1,0,0],
  ![0,0,0,1/64,0,0,0,0,0,1/2,3/25,48/97,-193/1952,1/2,1,0],
  ![1,-1/4,-1,2,0,0,0,0,0,0,-6/5,-130/97,-4/61,0,0,1]]

private def u0 : M := ![
  ![64,0,0,0,0,0,0,0,0,0,-32,0,0,-8,0,0],
  ![0,64,0,0,0,0,0,0,0,0,-96,-32,0,-8,-8,0],
  ![0,0,64,0,0,0,0,0,0,0,-144,-96,-32,-4,-8,-8],
  ![0,0,0,64,0,0,0,0,0,0,-128,-144,-96,0,-4,-8],
  ![0,0,0,0,4,0,0,0,0,0,32,64,64,-1/2,0,1],
  ![0,0,0,0,0,4,0,0,0,0,-96,-160,-144,1,-1/2,-5],
  ![0,0,0,0,0,0,4,0,0,0,128,192,160,-1,1,8],
  ![0,0,0,0,0,0,0,4,0,0,-96,-128,-96,1/2,-1,-7],
  ![0,0,0,0,0,0,0,0,4,0,57/2,24,9,1/8,1/2,3],
  ![0,0,0,0,0,0,0,0,0,4,28,105/2,49,-1/2,1/8,1],
  ![0,0,0,0,0,0,0,0,0,0,-100,-136,-104,0,0,-8],
  ![0,0,0,0,0,0,0,0,0,0,0,-388/25,-632/25,0,0,36/25],
  ![0,0,0,0,0,0,0,0,0,0,0,0,-1952/97,0,0,-100/97],
  ![0,0,0,0,0,0,0,0,0,0,0,0,0,1/2,-1/2,15/61],
  ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,1/4,-43/122],
  ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16/61]]

private def L : M := fun i j => if i < j then 0 else l0 i j
private def U : M := fun i j => if j < i then 0 else u0 i j

private theorem lower : L.IsLowerTriangular := by
  intro i j h
  exact ite_eq_left (show i < j from h)

private theorem upper : U.IsUpperTriangular := by
  intro i j h
  exact ite_eq_left (show j < i from h)

private def Q : M := (Int.castRingHom ℚ).mapMatrix integerMatrix

private theorem row0 : ∀ j, (L*U) 0 j = Q (perm 0) j := by decide +kernel
private theorem row1 : ∀ j, (L*U) 1 j = Q (perm 1) j := by decide +kernel
private theorem row2 : ∀ j, (L*U) 2 j = Q (perm 2) j := by decide +kernel
private theorem row3 : ∀ j, (L*U) 3 j = Q (perm 3) j := by decide +kernel
private theorem row4 : ∀ j, (L*U) 4 j = Q (perm 4) j := by decide +kernel
private theorem row5 : ∀ j, (L*U) 5 j = Q (perm 5) j := by decide +kernel
private theorem row6 : ∀ j, (L*U) 6 j = Q (perm 6) j := by decide +kernel
private theorem row7 : ∀ j, (L*U) 7 j = Q (perm 7) j := by decide +kernel
private theorem row8 : ∀ j, (L*U) 8 j = Q (perm 8) j := by decide +kernel
private theorem row9 : ∀ j, (L*U) 9 j = Q (perm 9) j := by decide +kernel
private theorem row10 : ∀ j, (L*U) 10 j = Q (perm 10) j := by decide +kernel
private theorem row11 : ∀ j, (L*U) 11 j = Q (perm 11) j := by decide +kernel
private theorem row12 : ∀ j, (L*U) 12 j = Q (perm 12) j := by decide +kernel
private theorem row13 : ∀ j, (L*U) 13 j = Q (perm 13) j := by decide +kernel
private theorem row14 : ∀ j, (L*U) 14 j = Q (perm 14) j := by decide +kernel
private theorem row15 : ∀ j, (L*U) 15 j = Q (perm 15) j := by decide +kernel

private theorem lu : L * U = Q.submatrix perm id := by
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

private theorem rational_det : Q.det = -(2:ℚ)^46 := by
  have h := congrArg Matrix.det lu
  rw [Matrix.det_mul,Matrix.det_permute,perm_sign] at h
  simp only [Units.val_one,Int.cast_one,one_mul] at h
  rw [← h,Matrix.det_of_isLowerTriangular L lower,Matrix.det_of_isUpperTriangular upper]
  decide +kernel

theorem integral_det : integerMatrix.det = -(2:ℤ)^46 := by
  have h := rational_det
  rw [Q,← RingHom.map_det] at h
  change (integerMatrix.det:ℚ) = _ at h
  exact_mod_cast h

theorem residue_det : (integerMatrix.det : ZMod 101) = 19 := by
  rw [integral_det]
  decide +kernel

theorem manuscript_det :
    (LinearMap.toMatrix' (fderiv ℝ (lowMap value) 0).toLinearMap).det = -(2:ℝ)^46 := by
  rw [columns_matrix,← RingHom.map_det,integral_det]
  norm_num

end
end MultiplicationBudget.Even32.Manuscript
