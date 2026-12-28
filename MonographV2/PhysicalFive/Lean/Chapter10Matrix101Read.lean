import Chapter10Matrix101M4
import Chapter10Matrix101M5
import Chapter10Matrix101N0
import Chapter10Matrix101N1
import Chapter10Matrix101N2
import Chapter10Matrix101N3
import Chapter10Matrix101N4
import Chapter10Matrix101N5
import Chapter10Matrix101N6
import Chapter10Matrix101F0
import Chapter10Matrix101F1
import Chapter10Matrix101F2
import Chapter10Matrix101F3
import Chapter10Matrix101F4
import Chapter10Matrix101F5
import Chapter10Matrix101F6

namespace MF25.Tables101.Check
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000
set_option linter.style.longLine false

noncomputable section

def shortJ : Fin 7 → Mat 9 9 := ![N0.A, N1.A, N2.A, N3.A, N4.A, N5.A, N6.A]
def fullJ : Fin 7 → Mat 39 39 := ![F0.A, F1.A, F2.A, F3.A, F4.A, F5.A, F6.A]
def shapeD : Fin 7 → Mat 4 39 := ![F0.D, F1.D, F2.D, F3.D, F4.D, F5.D, F6.D]
def shapeR : Fin 7 → Mat 4 5 := ![F0.R, F1.R, F2.R, F3.R, F4.R, F5.R, F6.R]

theorem nine (i : Fin 7) : (shortJ i).det = (![59,84,62,85,27,87,9] : Fin 7 → K) i := by
  fin_cases i
  · exact N0.determinant
  · exact N1.determinant
  · exact N2.determinant
  · exact N3.determinant
  · exact N4.determinant
  · exact N5.determinant
  · exact N6.determinant

theorem thirty_nine (i : Fin 7) : (fullJ i).det = (![80,2,97,9,83,37,27] : Fin 7 → K) i := by
  fin_cases i
  · exact F0.determinant
  · exact F1.determinant
  · exact F2.determinant
  · exact F3.determinant
  · exact F4.determinant
  · exact F5.determinant
  · exact F6.determinant

theorem shape_columns (i : Fin 7) (a : Fin 4) (j : Fin 5) :
    (shapeD i * (fullJ i)⁻¹) a (long j) = shapeR i a j := by
  fin_cases i
  · exact F0.response a j
  · exact F1.response a j
  · exact F2.response a j
  · exact F3.response a j
  · exact F4.response a j
  · exact F5.response a j
  · exact F6.response a j


def first4 (i : Fin 4) : Fin 7 := ![3,4,5,6] i
def first5 (i : Fin 5) : Fin 7 := ![3,4,5,6,3] i
def reducedNormals : Mat 4 4 := Matrix.of fun i j =>
  (shortJ (first4 i))⁻¹ (if i = 0 then 8 else 7) (short j)
def directNormals : Mat 4 4 := Matrix.of fun i j =>
  (fullJ (first4 i))⁻¹ (if i = 0 then 38 else 37) (long j.castSucc)
def extendedNormals : Mat 5 5 := Matrix.of fun i j =>
  (fullJ (first5 i))⁻¹ (if i = 0 then 38 else 37) (long j)

theorem reducedNormals_read : reducedNormals = M4.A := by
  ext i j
  fin_cases i
  · exact (N3.inv_columns 8 j).symm.trans ((by decide +kernel : ∀ j : Fin 4, N3.X 8 j = M4.A 0 j) j)
  · exact (N4.inv_columns 7 j).symm.trans ((by decide +kernel : ∀ j : Fin 4, N4.X 7 j = M4.A 1 j) j)
  · exact (N5.inv_columns 7 j).symm.trans ((by decide +kernel : ∀ j : Fin 4, N5.X 7 j = M4.A 2 j) j)
  · exact (N6.inv_columns 7 j).symm.trans ((by decide +kernel : ∀ j : Fin 4, N6.X 7 j = M4.A 3 j) j)

theorem directNormals_read : directNormals = M4.A := by
  ext i j
  fin_cases i
  · exact (F3.inv_columns 38 j.castSucc).symm.trans ((by decide +kernel : ∀ j : Fin 4, F3.X 38 j.castSucc = M4.A 0 j) j)
  · exact (F4.inv_columns 37 j.castSucc).symm.trans ((by decide +kernel : ∀ j : Fin 4, F4.X 37 j.castSucc = M4.A 1 j) j)
  · exact (F5.inv_columns 37 j.castSucc).symm.trans ((by decide +kernel : ∀ j : Fin 4, F5.X 37 j.castSucc = M4.A 2 j) j)
  · exact (F6.inv_columns 37 j.castSucc).symm.trans ((by decide +kernel : ∀ j : Fin 4, F6.X 37 j.castSucc = M4.A 3 j) j)

theorem extendedNormals_read : extendedNormals = M5.A := by
  ext i j
  fin_cases i
  · exact (F3.inv_columns 38 j).symm.trans ((by decide +kernel : ∀ j : Fin 5, F3.X 38 j = M5.A 0 j) j)
  · exact (F4.inv_columns 37 j).symm.trans ((by decide +kernel : ∀ j : Fin 5, F4.X 37 j = M5.A 1 j) j)
  · exact (F5.inv_columns 37 j).symm.trans ((by decide +kernel : ∀ j : Fin 5, F5.X 37 j = M5.A 2 j) j)
  · exact (F6.inv_columns 37 j).symm.trans ((by decide +kernel : ∀ j : Fin 5, F6.X 37 j = M5.A 3 j) j)
  · exact (F3.inv_columns 37 j).symm.trans ((by decide +kernel : ∀ j : Fin 5, F3.X 37 j = M5.A 4 j) j)


theorem both_minors :
    reducedNormals = directNormals ∧ reducedNormals.det = 20 ∧
    directNormals.det = 20 ∧ extendedNormals.det = 5 := by
  rw [reducedNormals_read,directNormals_read,extendedNormals_read,M4.determinant,M5.determinant]
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- A common vector in the tangent to both contact coordinates. -/
def direction : Fin 4 → K := ![25,30,1,1]
def apply4 (r : Fin 4 → K) := ∑ i, r i * direction i

theorem tangent :
    apply4 (fun i => (fullJ 3)⁻¹ 38 (long i.castSucc)) = 0 ∧
    apply4 (fun i => (fullJ 3)⁻¹ 37 (long i.castSucc)) = 0 := by
  change apply4 (fun i => extendedNormals 0 i.castSucc) = 0 ∧
    apply4 (fun i => extendedNormals 4 i.castSucc) = 0
  rw [extendedNormals_read]
  decide +kernel

def sensitivity (i : Fin 7) (a j : Fin 4) := (shapeD i * (fullJ i)⁻¹) a (long j.castSucc)

theorem speed (i : Fin 7) :
    apply4 (sensitivity i 0) = (![91,43,16,54,36,88,80] : Fin 7 → K) i := by
  unfold apply4 sensitivity
  simp_rw [shape_columns]
  fin_cases i <;> decide +kernel

theorem tangent_separation :
    Function.Injective (fun i => apply4 (sensitivity i 0)) := by
  intro i j e
  change apply4 (sensitivity i 0) = apply4 (sensitivity j 0) at e
  rw [speed,speed] at e
  have dif : Function.Injective (![91,43,16,54,36,88,80] : Fin 7 → K) := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  exact dif e

theorem all_twenty_one (i j : Fin 7) (hne : i ≠ j) :
    sensitivity i ≠ sensitivity j := by
  intro eq
  exact hne (tangent_separation (congrArg (fun m : Fin 4 → Fin 4 → K => apply4 (m 0)) eq))

#print axioms nine
#print axioms thirty_nine
#print axioms both_minors
#print axioms tangent
#print axioms tangent_separation
#print axioms all_twenty_one
end
end MF25.Tables101.Check
