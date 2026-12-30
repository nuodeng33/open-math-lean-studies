import KSFinalQjVariation

namespace KSFinal
noncomputable section
namespace QuarticJet
open Polynomial

variable {R : Type*} [CommRing R] {H : ℕ} {u b c d e : R}

def curve (a b : R) : R[X] := C a + C b * X

theorem on_diagonal (a b c d e f g h : R) :
    partials X X (curve a b) (curve e f) + partials 1 1 (curve c d) (curve g h) =
    jacobianLine (a+e) (b+f) (c+g) (d+h) := by
  simp only [partials,jacobianLine,curve,map_add]
  ring

theorem central_misses :
    (binary (X : R[X]) X + binary 1 1).coeff 2 = 0 := by
  rw [show binary (X : R[X]) X + binary 1 1 =
    C (2 : R) * X ^ 4 + C (2 : R) by simp only [binary,map_ofNat]; ring]
  simp only [coeff_add,coeff_C_mul_X_pow,coeff_C]
  norm_num

/-- Restrict every linear infinitesimal coordinate change to
(x,y,z,w)=(T,1,T,1). The coefficient of T^2 is forced. -/
theorem second_coeff {δ : R} (hn : δ ^ 2 = 0) (hH : 2 ≤ H)
    (a b c d e f g h : R) :
    (F H (C δ) (X+C δ*curve a b) (1+C δ*curve c d)
      (X+C δ*curve e f) (1+C δ*curve g h)).coeff 2 = δ := by
  have h2 : C δ ^ 2 = (0 : R[X]) := by rw [← map_pow,hn,map_zero]
  rw [variation h2 hH,on_diagonal,coeff_add,central_misses,coeff_C_mul,
    coeff_add,jacobian_misses]
  rw [show (X : R[X])*1*X*1 = X^2 by ring]
  simp

theorem no_change {δ : R} (hn : δ ^ 2 = 0) (hδ : δ ≠ 0) (hH : 2 ≤ H)
    (a b c d e f g h s : R) :
    F H (C δ) (X+C δ*curve a b) (1+C δ*curve c d)
      (X+C δ*curve e f) (1+C δ*curve g h) ≠
        C s * (binary X X + binary 1 1) := by
  intro ht
  have hh := second_coeff hn hH a b c d e f g h
  rw [ht,coeff_C_mul,central_misses,mul_zero] at hh
  exact hδ hh.symm

end QuarticJet
end
end KSFinal
