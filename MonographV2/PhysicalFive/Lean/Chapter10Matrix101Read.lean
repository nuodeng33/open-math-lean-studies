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
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
set_option linter.style.longLine false


noncomputable section

/-- Keeping the inverse identities as fields allows readout without reducing an inverse. -/
structure Entry where
  shortMatrix : Mat 9 9
  fullMatrix : Mat 39 39
  shape : Mat 4 39
  shortValue : K
  fullValue : K
  shortInv : Mat 9 4
  fullInv : Mat 39 5
  readout : Mat 4 5
  short_det : shortMatrix.det = shortValue
  full_det : fullMatrix.det = fullValue
  short_read : ∀ i j, shortInv i j = shortMatrix⁻¹ i (short j)
  full_read : ∀ i j, fullInv i j = fullMatrix⁻¹ i (long j)
  shape_read : ∀ i j, (shape * fullMatrix⁻¹) i (long j) = readout i j

def table0 : Entry where
  shortMatrix := N0.A
  fullMatrix := F0.A
  shape := F0.D
  shortValue := 59
  fullValue := 80
  shortInv := N0.X
  fullInv := F0.X
  readout := F0.R
  short_det := N0.determinant
  full_det := F0.determinant
  short_read := N0.inv_columns
  full_read := F0.inv_columns
  shape_read := F0.response

def table1 : Entry where
  shortMatrix := N1.A
  fullMatrix := F1.A
  shape := F1.D
  shortValue := 84
  fullValue := 2
  shortInv := N1.X
  fullInv := F1.X
  readout := F1.R
  short_det := N1.determinant
  full_det := F1.determinant
  short_read := N1.inv_columns
  full_read := F1.inv_columns
  shape_read := F1.response

def table2 : Entry where
  shortMatrix := N2.A
  fullMatrix := F2.A
  shape := F2.D
  shortValue := 62
  fullValue := 97
  shortInv := N2.X
  fullInv := F2.X
  readout := F2.R
  short_det := N2.determinant
  full_det := F2.determinant
  short_read := N2.inv_columns
  full_read := F2.inv_columns
  shape_read := F2.response

def table3 : Entry where
  shortMatrix := N3.A
  fullMatrix := F3.A
  shape := F3.D
  shortValue := 85
  fullValue := 9
  shortInv := N3.X
  fullInv := F3.X
  readout := F3.R
  short_det := N3.determinant
  full_det := F3.determinant
  short_read := N3.inv_columns
  full_read := F3.inv_columns
  shape_read := F3.response

def table4 : Entry where
  shortMatrix := N4.A
  fullMatrix := F4.A
  shape := F4.D
  shortValue := 27
  fullValue := 83
  shortInv := N4.X
  fullInv := F4.X
  readout := F4.R
  short_det := N4.determinant
  full_det := F4.determinant
  short_read := N4.inv_columns
  full_read := F4.inv_columns
  shape_read := F4.response

def table5 : Entry where
  shortMatrix := N5.A
  fullMatrix := F5.A
  shape := F5.D
  shortValue := 87
  fullValue := 37
  shortInv := N5.X
  fullInv := F5.X
  readout := F5.R
  short_det := N5.determinant
  full_det := F5.determinant
  short_read := N5.inv_columns
  full_read := F5.inv_columns
  shape_read := F5.response

def table6 : Entry where
  shortMatrix := N6.A
  fullMatrix := F6.A
  shape := F6.D
  shortValue := 9
  fullValue := 27
  shortInv := N6.X
  fullInv := F6.X
  readout := F6.R
  short_det := N6.determinant
  full_det := F6.determinant
  short_read := N6.inv_columns
  full_read := F6.inv_columns
  shape_read := F6.response


def entry : Fin 7 → Entry := ![table0,table1,table2,table3,table4,table5,table6]
def shortJ (i : Fin 7) := (entry i).shortMatrix
def fullJ (i : Fin 7) := (entry i).fullMatrix
def shapeD (i : Fin 7) := (entry i).shape
def shapeR (i : Fin 7) := (entry i).readout

private theorem short_table : ∀ i, (entry i).shortValue =
    (![59,84,62,85,27,87,9] : Fin 7 → K) i := by decide +kernel

private theorem long_table : ∀ i, (entry i).fullValue =
    (![80,2,97,9,83,37,27] : Fin 7 → K) i := by decide +kernel

theorem nine (i : Fin 7) : (shortJ i).det = (![59,84,62,85,27,87,9] : Fin 7 → K) i :=
  (entry i).short_det.trans (short_table i)

theorem thirty_nine (i : Fin 7) : (fullJ i).det = (![80,2,97,9,83,37,27] : Fin 7 → K) i :=
  (entry i).full_det.trans (long_table i)

theorem shape_columns (i : Fin 7) (a : Fin 4) (j : Fin 5) :
    (shapeD i * (fullJ i)⁻¹) a (long j) = shapeR i a j :=
  (entry i).shape_read a j

def first4 : Fin 4 → Fin 7 := ![3,4,5,6]
def first5 : Fin 5 → Fin 7 := ![3,4,5,6,3]
def reducedNormals : Mat 4 4 := Matrix.of fun i j =>
  (entry (first4 i)).shortInv (if i = 0 then 8 else 7) j
def directNormals : Mat 4 4 := Matrix.of fun i j =>
  (entry (first4 i)).fullInv (if i = 0 then 38 else 37) j.castSucc
def extendedNormals : Mat 5 5 := Matrix.of fun i j =>
  (entry (first5 i)).fullInv (if i = 0 then 38 else 37) j

private theorem reduced_values (i j : Fin 4) :
    (entry (first4 i)).shortInv (if i = 0 then 8 else 7) j = M4.A i j := by
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem direct_values (i j : Fin 4) :
    (entry (first4 i)).fullInv (if i = 0 then 38 else 37) j.castSucc = M4.A i j := by
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem extended_values (i j : Fin 5) :
    (entry (first5 i)).fullInv (if i = 0 then 38 else 37) j = M5.A i j := by
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem reducedNormals_inverse (i j : Fin 4) :
    reducedNormals i j = (shortJ (first4 i))⁻¹ (if i = 0 then 8 else 7) (short j) :=
  (entry (first4 i)).short_read (if i = 0 then 8 else 7) j

theorem directNormals_inverse (i j : Fin 4) :
    directNormals i j = (fullJ (first4 i))⁻¹ (if i = 0 then 38 else 37) (long j.castSucc) :=
  (entry (first4 i)).full_read (if i = 0 then 38 else 37) j.castSucc

theorem extendedNormals_inverse (i j : Fin 5) :
    extendedNormals i j = (fullJ (first5 i))⁻¹ (if i = 0 then 38 else 37) (long j) :=
  (entry (first5 i)).full_read (if i = 0 then 38 else 37) j

theorem reducedNormals_read : reducedNormals = M4.A :=
  Matrix.ext reduced_values

theorem directNormals_read : directNormals = M4.A :=
  Matrix.ext direct_values

theorem extendedNormals_read : extendedNormals = M5.A :=
  Matrix.ext extended_values

theorem both_minors :
    reducedNormals = directNormals ∧ reducedNormals.det = 20 ∧
    directNormals.det = 20 ∧ extendedNormals.det = 5 :=
  ⟨reducedNormals_read.trans directNormals_read.symm,
    (congrArg Matrix.det reducedNormals_read).trans M4.determinant,
    (congrArg Matrix.det directNormals_read).trans M4.determinant,
    (congrArg Matrix.det extendedNormals_read).trans M5.determinant⟩

def direction : Fin 4 → K := ![25,30,1,1]
def apply4 (r : Fin 4 → K) := ∑ i, r i * direction i

theorem tangent :
    apply4 (fun i => extendedNormals 0 i.castSucc) = 0 ∧
    apply4 (fun i => extendedNormals 4 i.castSucc) = 0 := by decide +kernel

def sensitivity (i : Fin 7) (a j : Fin 4) := shapeR i a j.castSucc

theorem sensitivity_inverse (i : Fin 7) (a j : Fin 4) :
    sensitivity i a j = (shapeD i * (fullJ i)⁻¹) a (long j.castSucc) :=
  (shape_columns i a j.castSucc).symm

theorem speed (i : Fin 7) :
    apply4 (sensitivity i 0) = (![91,43,16,54,36,88,80] : Fin 7 → K) i := by
  fin_cases i <;> decide +kernel

theorem tangent_separation :
    Function.Injective (fun i => apply4 (sensitivity i 0)) := by
  have dif : Function.Injective (![91,43,16,54,36,88,80] : Fin 7 → K) := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  exact fun i j e => dif ((speed i).symm.trans (e.trans (speed j)))

theorem all_twenty_one (i j : Fin 7) (hne : i ≠ j) :
    sensitivity i ≠ sensitivity j := by
  intro eq
  exact hne (tangent_separation (congrArg (fun m : Fin 4 → Fin 4 → K => apply4 (m 0)) eq))

#print axioms nine
#print axioms thirty_nine
#print axioms reducedNormals_inverse
#print axioms directNormals_inverse
#print axioms extendedNormals_inverse
#print axioms sensitivity_inverse
#print axioms both_minors
#print axioms tangent
#print axioms tangent_separation
#print axioms all_twenty_one
end
end MF25.Tables101.Check
