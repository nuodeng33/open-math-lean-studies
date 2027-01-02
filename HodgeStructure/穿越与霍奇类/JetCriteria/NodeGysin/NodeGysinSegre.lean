import NodeGysinTop

noncomputable section
open PowerSeries
namespace NodeGysin
variable {R S : Type*} [CommRing R] [CommRing S]

namespace Bundle
variable (M : Bundle R S)

/-- Rank r quotient, and a rank d + 1 subbundle. V = A ⊕ G. -/
structure Flag (M : Bundle R S) where
  r : ℕ
  A : R⟦X⟧
  F : R⟦X⟧
  cR : R⟦X⟧
  G : R⟦X⟧
  segV : R⟦X⟧
  U : S⟦X⟧
  segA : A * M.seg = 1
  quotient : F = A * cR
  complement : G * dual F = 1
  sum : A * G * segV = 1
  line : PowerSeries.map M.pull F = (1 - X * C M.ξ) * U

namespace Flag
variable {M : Bundle R S} (H : M.Flag)

theorem recover : H.F * M.seg = H.cR := by
  rw [H.quotient, mul_right_comm, H.segA, one_mul]

theorem dual_recover : dual H.F * M.seg = H.segV := by
  calc
    dual H.F * M.seg = (H.A * H.G * H.segV) * (dual H.F * M.seg) := by
      rw [H.sum, one_mul]
    _ = (H.A * M.seg) * (H.G * dual H.F) * H.segV := by ring
    _ = _ := by rw [H.segA, H.complement, one_mul, one_mul]

def exceptional : R :=
  2 * M.push (top M.ξ (H.r + M.d) H.U) - coeff H.r H.segV

theorem signed_top : H.exceptional = (-1 : R) ^ (H.r + M.d) * coeff H.r H.cR := by
  unfold exceptional
  rw [M.twice_push H.F H.U H.r H.line, H.dual_recover, H.recover, add_sub_cancel_left]

theorem exact_read : H.exceptional = 0 ↔ coeff H.r H.cR = 0 := by
  rw [H.signed_top]
  exact (isUnit_one.neg.pow _).mul_right_eq_zero

end Flag
end Bundle
end NodeGysin
