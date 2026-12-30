import KSFinalDiagram
import KSFullSplit

namespace KSFinal
noncomputable section
open Forms KSFull
namespace Actual

local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)


/-- Transposing the axes keeps the measured quartic on the original
    two-form side throughout. -/
def χ : QMatˣ := ⟨actual.χ,actual.dual,actual.inverse,actual.inverse'⟩

theorem skew : χ.val.transpose = -χ.val := actual.skew

def axes (d : ℚ) : Axis → QMat := Fin.cons (pos d) (eV d)

def weight (d : ℚ) : Axis → ℚ := Fin.cons d (nuV d)

theorem axis_fixed (d : ℚ) (i : Axis) : qProject (axes d i) = axes d i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact qprojPos d
  · simpa only [axes,Fin.cons_succ] using qprojV d j

theorem weight_ne {d : ℚ} (hd : d ≠ 0) (i : Axis) : weight d i ≠ 0 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact hd
  · simpa only [weight,Fin.cons_succ] using nuV_ne hd j

theorem orthogonal (d : ℚ) (i j : Axis) :
    KSFull.pairing (axes d i) (axes d j) = if i=j then weight d i else 0 := by
  refine Fin.cases ?_ (fun k => ?_) i <;> refine Fin.cases ?_ (fun l => ?_) j
  · simp [axes,weight,pairPos]
  · simp [axes,pairVPos,Ne.symm (Fin.succ_ne_zero _)]
  · rw [pairComm]
    simp [axes,pairVPos]
  · simp [axes,weight,pairV]

theorem axis_square (d : ℚ) (i : Axis) :
    axes d i * axes d i = weight d i • (1 : QMat) := by
  have h := antiFull _ _ (axis_fixed d i) (axis_fixed d i)
  rw [orthogonal,ite_eq_left rfl,mul_smul,two_smul] at h
  ext a b
  have z := congrFun (congrFun h a) b
  simp only [Matrix.add_apply] at z
  rw [← two_mul,← two_mul] at z
  exact mul_left_cancel₀ (by norm_num : (2:ℚ) ≠ 0) z

theorem anti (d : ℚ) (i j : Axis) (hne : i ≠ j) :
    axes d i * axes d j = -(axes d j * axes d i) := by
  have h := antiFull _ _ (axis_fixed d i) (axis_fixed d j)
  rw [orthogonal,ite_eq_right hne,mul_zero,zero_smul] at h
  exact eq_neg_of_add_eq_zero_left h

def system {d : ℚ} (hd : d ≠ 0) : Family ℚ Axis QMat where
  E i := (axes d i).transpose
  ν := weight d
  nz := weight_ne hd
  sq i := by rw [← Matrix.transpose_mul,axis_square,Matrix.transpose_smul,Matrix.transpose_one]
  anti i j h := by rw [← Matrix.transpose_mul,anti d _ _ h.symm,Matrix.transpose_neg,
    Matrix.transpose_mul]

theorem good_of_projected (x : QMat) (h : qProject x=x) : actual.good x := by
  rw [← h,qprojApply]
  apply actual.goodSum _ _
  intro i
  exact actual.goodSmul _ (actual.goodE i)

theorem compatible {d : ℚ} (hd : d ≠ 0) (i : Axis) :
    ((system hd).E i).transpose * χ.val = χ.val * (system hd).E i := by
  have h' := (actual.adjoint (axes d i)).mp (good_of_projected _ (axis_fixed d i))
  have h := congrArg (fun t => actual.χ * t * actual.χ) h'
  change (axes d i).transpose.transpose * actual.χ = actual.χ * (axes d i).transpose
  rw [Matrix.transpose_transpose]
  rw [← Matrix.mul_assoc actual.χ actual.dual,actual.inverse,one_mul,
    Matrix.mul_assoc,Matrix.mul_assoc,actual.inverse',mul_one] at h
  exact h.symm

end Actual
end
end KSFinal
