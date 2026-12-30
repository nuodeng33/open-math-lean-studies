import KSFinalSplitFixed

namespace KSFinal
noncomputable section
namespace Quartic


open KSFull KSFinal.Actual KSFinal.Forms KSClifford KSClifford.System
variable {d : ℚ} {x y : Fin 8 → ℝ}

local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)


theorem type_scale {B : QMat} (h : typeTwo d x y B) (a : ℚ) :
    typeTwo d x y (a • B) := by
  refine ⟨by rw [Matrix.transpose_smul,h.1,smul_neg],?_⟩
  rw [D₂,change_smul,mul_smul_comm,smul_mul_assoc,← smul_add]
  exact congrArg ((Rat.castHom ℝ a) • ·) h.2 |>.trans (smul_zero _)

theorem marked_type (he : vDot ℝ d x y=0) : typeTwo d x y (pos d * actual.χ) := by
  refine ⟨?_,?_⟩
  · have h := (actual.adjoint (pos d)).mp (good_of_projected _ (qprojPos d))
    have h' := congrArg (fun T => actual.χ * T * actual.χ) h
    rw [← Matrix.mul_assoc actual.χ actual.dual,actual.inverse,one_mul,
      Matrix.mul_assoc,Matrix.mul_assoc,actual.inverse',mul_one] at h'
    rw [Matrix.transpose_mul,actual.skew,neg_mul,h']
  · have h := (chi_type he).2
    change D₂ _ (fibre ℝ).χ=0 at h
    rw [map_mul]
    change D₂ _ (_ * (fibre ℝ).χ)=0
    have hm := normalPeriod ℝ d x y
    unfold intertwines at hm
    rw [(fibre ℝ).dPlane h,hm,sub_self,zero_mul]

theorem type_iff (hd : d ≠ 0) (he : vDot ℝ d x y=0) (hc : complete d x y) (B : QMat) :
    typeTwo d x y B ↔ ∃ a b : ℚ, B=a • actual.χ+b • (pos d*actual.χ) := by
  refine ⟨rational_divisors hd hc he,?_⟩
  rintro ⟨a,b,rfl⟩
  exact two_add _ _ (type_scale (chi_type he) a) (type_scale (marked_type he) b)

theorem marked_independent (hd : d ≠ 0) (a b : ℚ)
    (h : a • actual.χ + b • (pos d * actual.χ) = 0) : a = 0 ∧ b = 0 := by
  have hz := congrArg (· * actual.dual) h
  rw [add_mul,smul_mul_assoc,smul_mul_assoc,mul_assoc,actual.inverse,mul_one,zero_mul] at hz
  have hu := congrArg Matrix.transpose hz
  rw [Matrix.transpose_add,Matrix.transpose_smul,Matrix.transpose_smul,Matrix.transpose_one,
    Matrix.transpose_zero] at hu
  have ha : a • (1:QMat) ∈ (system hd).Z :=
    (system hd).Z.smul_mem (system hd).Z.one_mem _
  have hb : b • (1:QMat) ∈ (system hd).Z :=
    (system hd).Z.smul_mem (system hd).Z.one_mem _
  have hv : a • (1:QMat)+(system hd).E 0 * (b • (1:QMat)) = 0 := by
    rw [mul_smul_comm,mul_one]
    exact hu
  obtain ⟨h1,h2⟩ := split_unique hd ha hb hv
  exact ⟨(smul_eq_zero.mp h1).resolve_right one_ne_zero,
    (smul_eq_zero.mp h2).resolve_right one_ne_zero⟩

end Quartic
end
end KSFinal
