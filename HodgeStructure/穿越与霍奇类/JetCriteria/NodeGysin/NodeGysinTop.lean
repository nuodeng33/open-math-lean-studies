import NodeGysinPush

noncomputable section
open PowerSeries
namespace NodeGysin
variable {R S : Type*} [CommRing R] [CommRing S]

theorem push_sign (P : S →+ R) (n : ℕ) (u : S) :
    P ((-1 : S) ^ n * u) = (-1 : R) ^ n * P u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_assoc, neg_one_mul, map_neg, ih, mul_assoc, neg_one_mul]

/-- Top Chern class of a dual bundle tensored with a line with first class x.
    The total Chern series U has rank n in the geometric specialization. -/
def top (x : S) (n : ℕ) (U : S⟦X⟧) : S :=
  coeff n (dual U * series x)

theorem top_sum (x : S) (n : ℕ) (U : S⟦X⟧) :
    top x n U = ∑ p ∈ Finset.antidiagonal n,
      (-1 : S) ^ p.1 * coeff p.1 U * x ^ p.2 := by
  unfold top
  rw [coeff_mul]
  exact Finset.sum_congr rfl fun _ _ => by rw [dual_coeff, series_coeff]

namespace Bundle

variable (M : Bundle R S)

/-- Pushed excess, before identifying the two Segre series. -/
theorem twice_push (F : R⟦X⟧) (U : S⟦X⟧) (r : ℕ)
    (line : PowerSeries.map M.pull F = (1 - X * C M.ξ) * U) :
    2 * M.push (top M.ξ (r+M.d) U) =
      coeff r (dual F * M.seg) + (-1 : R) ^ (r + M.d) * coeff r (F * M.seg) := by
  have base := congrArg (fun f => M.push (coeff (r + M.d) f))
    (dual_excess M.ξ _ U line)
  rw [map_add, map_add, map_add, map_add, dual_map, M.moment, dual_coeff, push_sign] at base
  have idU : M.push (coeff (r+M.d) U) = coeff r (F * M.seg) := by
    rw [← remove_line M.ξ _ U line, M.moment]
  rw [idU] at base
  rw [two_mul]
  unfold top
  exact base

end Bundle
end NodeGysin
