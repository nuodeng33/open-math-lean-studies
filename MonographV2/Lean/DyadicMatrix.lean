import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Data.ZMod.Basic
import RationalInterval
open scoped BigOperators
namespace ChapterSixVolume
theorem dyadicMatrix_det_ne_zero {n : ℕ} (B C : Matrix (Fin n) (Fin n) ℤ) (S : ℤ) (hS : S ≠ 0)
    (hw : ∀ i j, (∑ k, B i k*C k j) % 1009 = if i=j then 1 else 0) :
    Matrix.det (((S:ℝ)⁻¹) • B.map (fun x:ℤ=>(x:ℝ))) ≠ 0 := by
  let A := B.map (fun x:ℤ=>(x:ZMod 1009))
  let D := C.map (fun x:ℤ=>(x:ZMod 1009))
  have hab : A*D=1 := by
    ext i j
    have h := congrArg (fun x:ℤ=>(x:ZMod 1009)) (hw i j)
    change (((∑ k, B i k*C k j) % ((1009:ℕ):ℤ):ℤ):ZMod 1009) = _ at h
    rw [ZMod.intCast_mod _ 1009] at h
    change (∑ k, (B i k:ZMod 1009)*(C k j:ZMod 1009)) = (1:Matrix (Fin n) (Fin n) (ZMod 1009)) i j
    simpa [Matrix.one_apply] using h
  have hA : A.det ≠ 0 := by
    intro h
    have hdet : A.det*D.det=1 := by rw [←Matrix.det_mul,hab,Matrix.det_one]
    rw [h,zero_mul] at hdet
    exact (by decide +kernel : (0:ZMod 1009)≠1) hdet
  have hB : B.det ≠ 0 := by
    intro h
    apply hA
    change (B.map (fun x:ℤ=>(x:ZMod 1009))).det=0
    rw [←Int.cast_det,h,Int.cast_zero]
  rw [Matrix.det_smul,←Int.cast_det]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (by exact_mod_cast hS))) (by exact_mod_cast hB)
#print axioms dyadicMatrix_det_ne_zero
end ChapterSixVolume
