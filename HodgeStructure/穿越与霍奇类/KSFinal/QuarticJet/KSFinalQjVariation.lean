import KSFinalQjReadout

namespace KSFinal
noncomputable section
namespace QuarticJet
open Polynomial

variable {R : Type*} [CommRing R] {H : ℕ} {u b c d e : R}

def binary (x z : R) := x * z ^ 3 + x ^ 3 * z

def partials (x z p q : R) :=
  p * (z ^ 3 + 3 * x ^ 2 * z) + q * (3 * x * z ^ 2 + x ^ 3)

theorem binary_delta {δ : R} (hn : δ ^ 2 = 0) (x z p q : R) :
    binary (x + δ*p) (z + δ*q) =
      binary x z + δ * partials x z p q := by
  unfold binary partials
  linear_combination
    (3*x*z*q^2 + x*δ*q^3 + 3*p*z^2*q + 3*p*δ*z*q^2 + δ^2*p*q^3 +
      3*z*x*p^2 + z*δ*p^3 + 3*q*x^2*p + 3*q*δ*x*p^2 + δ^2*q*p^3) * hn

theorem fix_product {δ : R} (hn : δ ^ 2 = 0) (x y p q : R) :
    δ * ((x + δ*p) * (y + δ*q)) = δ * (x*y) := by
  linear_combination (x*q + p*y + δ*p*q) * hn

theorem fix_four {δ : R} (hn : δ ^ 2 = 0) (x y z w p q r s : R) :
    δ * (x+δ*p) * (y+δ*q) * (z+δ*r) * (w+δ*s) = δ * (x*y*z*w) := by
  rw [mul_assoc δ,fix_product hn]
  calc
    _ = x*y * (δ * ((z+δ*r)*(w+δ*s))) := by ring
    _ = _ := by rw [fix_product hn]; ring

theorem variation {δ : R} (hn : δ ^ 2 = 0) (hH : 2 ≤ H) (x y z w p q r s : R) :
    F H δ (x+δ*p) (y+δ*q) (z+δ*r) (w+δ*s) =
      binary x z + binary y w +
        δ * (partials x z p r + partials y w q s + x*y*z*w) := by
  rw [F, pow_eq_zero_of_le hH hn,zero_mul,zero_mul,add_zero,fix_four hn]
  rw [show (x+δ*p) * (z+δ*r)^3 + (x+δ*p)^3 * (z+δ*r) =
    binary (x+δ*p) (z+δ*r) from rfl]
  rw [add_assoc (binary _ _) ((y+δ*q) * _), ← binary, binary_delta hn, binary_delta hn]
  ring

end QuarticJet
end
end KSFinal
