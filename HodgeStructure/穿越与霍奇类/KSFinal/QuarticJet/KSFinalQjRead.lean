import KSFinalQjEquation

namespace KSFinal
noncomputable section
namespace QuarticJet
open Polynomial

variable {R : Type*} [CommRing R] {H : ℕ} {u b c d e : R}

def Coefficients (H : ℕ) (u b c d e : R) : Prop :=
  b + b ^ 3 = 0 ∧
  c + 3 * b ^ 2 * c + d ^ 3 + u * b * d = 0 ∧
  3 * b * c ^ 2 + 3 * d ^ 2 * e + u * (b * e + c * d) + u ^ H = 0 ∧
  c ^ 3 + d + 3 * d * e ^ 2 + u * c * e = 0 ∧
  e + e ^ 3 = 0

theorem read_line (hf : restricted H u b c d e = 0) :
    Coefficients H u b c d e := by
  rw [expand_line] at hf
  have h (i : ℕ) := congrArg (fun g : R[X] => g.coeff i) hf
  unfold Coefficients
  refine ⟨?_,?_,?_,?_,?_⟩
  · have hh := h 0
    simp only [linePoly,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C,coeff_zero] at hh
    norm_num at hh
    exact hh
  · have hh := h 1
    simp only [linePoly,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C,coeff_zero] at hh
    norm_num at hh
    exact hh
  · have hh := h 2
    simp only [linePoly,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C,coeff_zero] at hh
    norm_num at hh
    exact hh
  · have hh := h 3
    simp only [linePoly,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C,coeff_zero] at hh
    norm_num at hh
    exact hh
  · have hh := h 4
    simp only [linePoly,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C,coeff_zero] at hh
    norm_num at hh
    exact hh

theorem vanish_line (hf : Coefficients H u b c d e) :
    restricted H u b c d e = 0 := by
  obtain ⟨hb,hc,hm,hd,he⟩ := hf
  rw [expand_line]
  simp [linePoly,hb,hc,hm,hd,he]

end QuarticJet
end
end KSFinal
