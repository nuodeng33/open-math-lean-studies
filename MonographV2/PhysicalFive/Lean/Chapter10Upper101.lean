import Chapter10Jet101
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FinCases

/-! The twelve unscaled upper rows in columns f36 through f40, g36
through g39, η, λ, ℓ. A triangular factorization avoids permutation expansion. -/
namespace StructureCompetition.Physical45.CompensationRoots.Check101
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3500000
set_option linter.style.longLine false

open Matrix

def upperAction (x : Fin 12 → K) : Fin 12 → K :=
  ![(-1)*x 0 + (4)*x 5 + (-49255331191/183184128)*x 9 + (-18689/516)*x 10 + (-5)*x 11,
    (-1)*x 0 + (-1)*x 1 + (3)*x 5 + (4)*x 6 + (722765496949/47261505024)*x 9 + (-4079945/133128)*x 10,
    (-1)*x 1 + (-1)*x 2 + (3)*x 6 + (4)*x 7 + (-1822588148885/23630752512)*x 9 + (-716665/66564)*x 10,
    x 0 + (-1)*x 2 + (-1)*x 3 + (-1)*x 5 + (3)*x 7 + (4)*x 8 + (-5779574809787/47261505024)*x 9 + (-3618497/133128)*x 10,
    (-1)*x 0 + x 1 + (-1)*x 3 + (-1)*x 4 + (-1)*x 6 + (3)*x 8 + (749710316303/2953844064)*x 9 + (525385/11094)*x 10,
    x 0 + (-1)*x 1 + x 2 + (-1)*x 4 + x 5 + (-1)*x 7 + (-1608044132563/11815376256)*x 9 + (-485453/33282)*x 10,
    x 1 + (-1)*x 2 + x 3 + x 5 + x 6 + (-1)*x 8 + (213201583279/2953844064)*x 9 + (166144/16641)*x 10,
    x 2 + (-1)*x 3 + x 4 + x 6 + x 7 + (-8721459691/11815376256)*x 9 + (145567/33282)*x 10,
    x 3 + (-1)*x 4 + x 7 + x 8 + (-793928173/68694048)*x 9 + (-436/129)*x 10,
    x 4 + x 8 + (-8/9)*x 10,
    x 8 + (-4/3)*x 10,
    x 3 + (-1)*x 8 + (-783751277/274776192)*x 9 + (-671/387)*x 10 + (-2)*x 11]

def M12 : Matrix (Fin 12) (Fin 12) K :=
  Matrix.of fun i j => upperAction (fun k => if j = k then 1 else 0) i

theorem denominator_check :
    (3:K) ≠ 0 ∧
    (9:K) ≠ 0 ∧
    (129:K) ≠ 0 ∧
    (387:K) ≠ 0 ∧
    (516:K) ≠ 0 ∧
    (11094:K) ≠ 0 ∧
    (16641:K) ≠ 0 ∧
    (33282:K) ≠ 0 ∧
    (66564:K) ≠ 0 ∧
    (133128:K) ≠ 0 ∧
    (68694048:K) ≠ 0 ∧
    (183184128:K) ≠ 0 ∧
    (274776192:K) ≠ 0 ∧
    (2953844064:K) ≠ 0 ∧
    (11815376256:K) ≠ 0 ∧
    (23630752512:K) ≠ 0 ∧
    (47261505024:K) ≠ 0 := by decide +kernel

def L12 : Matrix (Fin 12) (Fin 12) K := Matrix.of fun i =>
  ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![100, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 100, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0],
    ![100, 1, 100, 0, 1, 1, 0, 0, 0, 0, 0, 0],
    ![0, 100, 1, 100, 0, 65, 1, 0, 0, 0, 0, 0],
    ![0, 0, 100, 1, 100, 86, 40, 1, 0, 0, 0, 0],
    ![0, 0, 0, 100, 1, 80, 88, 83, 1, 0, 0, 0],
    ![0, 0, 0, 0, 100, 50, 20, 49, 76, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 81, 9, 1, 0],
    ![0, 0, 0, 100, 0, 29, 7, 37, 78, 26, 91, 1]] i

def U12 : Matrix (Fin 12) (Fin 12) K := Matrix.of fun i =>
  ![![100, 0, 0, 0, 0, 4, 0, 0, 0, 36, 18, 96],
    ![0, 100, 0, 0, 0, 100, 4, 0, 0, 7, 78, 5],
    ![0, 0, 100, 0, 0, 1, 100, 4, 0, 70, 9, 96],
    ![0, 0, 0, 100, 0, 2, 1, 100, 4, 11, 12, 0],
    ![0, 0, 0, 0, 100, 94, 2, 1, 100, 56, 68, 10],
    ![0, 0, 0, 0, 0, 14, 94, 2, 1, 85, 44, 76],
    ![0, 0, 0, 0, 0, 0, 58, 67, 39, 96, 28, 19],
    ![0, 0, 0, 0, 0, 0, 0, 84, 66, 32, 80, 82],
    ![0, 0, 0, 0, 0, 0, 0, 0, 5, 18, 16, 77],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 40, 94, 100],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 45, 34],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 97]] i


theorem lu : L12 * U12 = M12 := by
  have h : ∀ i j : Fin 12, (L12 * U12) i j = M12 i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  exact Matrix.ext h

theorem dl : L12.det = 1 := by
  have l : ∀ i j : Fin 12, i < j → L12 i j = 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  rw [det_of_isLowerTriangular L12 (fun i j h => l i j h)]
  decide +kernel

theorem du : U12.det = 38 := by
  have u : ∀ i j : Fin 12, j < i → U12 i j = 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  rw [det_of_isUpperTriangular (M:=U12) (fun i j h => u i j h)]
  decide +kernel

theorem upper_det : M12.det = 38 := by rw [← lu, det_mul, dl, du, one_mul]

#print axioms upper_det
end StructureCompetition.Physical45.CompensationRoots.Check101
