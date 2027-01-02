import NodeGysinSeries

noncomputable section
open PowerSeries
namespace NodeGysin

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Coefficientwise additive transfer. -/
def transfer (P : S →+ R) (F : S⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk (fun n => P (coeff n F))

theorem transfer_coeff (P : S →+ R) (F : S⟦X⟧) (n : ℕ) :
    coeff n (transfer P F) = P (coeff n F) :=
  coeff_mk n _

/-- Projection formula, transported through the antidiagonal convolution. -/
theorem projection (P : S →+ R) (f : R →+* S)
    (pushmul : ∀ (w : R) z, P (f w * z) = w * P z) (F : R⟦X⟧) (A : S⟦X⟧) :
    transfer P (PowerSeries.map f F * A) = F * transfer P A := by
  apply PowerSeries.ext
  intro n
  rw [transfer_coeff, coeff_mul, coeff_mul, map_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [coeff_map, pushmul, transfer_coeff]

/-- d equals the fibre dimension of P(A) and seg is the Segre series of A. -/
structure Bundle (R S : Type*) [CommRing R] [CommRing S] where
  d : ℕ
  pull : R →+* S
  push : S →+ R
  pushmul : ∀ w z, push (pull w * z) = w * push z
  ξ : S
  seg : R⟦X⟧
  lower : ∀ n, n < d → push (ξ ^ n) = 0
  upper : ∀ n, push (ξ ^ (n+d)) = coeff n seg

namespace Bundle
variable (M : Bundle R S)

theorem measure : transfer M.push (series M.ξ) = M.seg * X ^ M.d := by
  apply PowerSeries.ext
  intro n
  rw [transfer_coeff, series_coeff, coeff_mul_X_pow']
  split
  next h =>
    conv_lhs => rw [← Nat.sub_add_cancel h]
    rw [M.upper]
  next h => exact M.lower n (Nat.lt_of_not_le h)

theorem moment (F : R⟦X⟧) (n : ℕ) :
    M.push (coeff (n+M.d) (PowerSeries.map M.pull F * series M.ξ)) =
      coeff n (F * M.seg) := by
  rw [← transfer_coeff, projection M.push M.pull M.pushmul, M.measure, ← mul_assoc,
    coeff_mul_X_pow]

end Bundle
end NodeGysin
