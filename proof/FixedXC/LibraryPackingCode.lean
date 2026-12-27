module

public import FixedXC.MenuProfile
import Mathlib.Algebra.Order.Floor.Semiring

/-! Discretize the scaled readout coefficients of one dictionary. The code
has w coordinates, each drawn from a set of size linear in the grid side. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC.Library.Packing

open PolygonXC.Dictionary

variable {n w s N q : ℕ}

def bins (s N : ℕ) := s * 2 * N + 1

private theorem round_down (hq : 0 < q) (hN : 0 < N) {x : ℝ}
    (hx : 0 ≤ x) (hu : x ≤ (s : ℝ) * q * 2) :
    ∃ b : Fin (bins s N * q),
      0 ≤ x - (b.val : ℝ) / N ∧ x - (b.val : ℝ) / N ≤ 1 / (N : ℝ) := by
  have hp : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hz := mul_nonneg hx hp.le
  have hb : ⌊x * N⌋₊ < bins s N * q := by
    apply (Nat.floor_lt hz).mpr
    unfold bins
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hu hp.le, (Nat.cast_pos (α := ℝ)).mpr hq]
  refine ⟨⟨_,hb⟩, sub_nonneg.mpr ((div_le_iff₀ hp).mpr (Nat.floor_le hz)), ?_⟩
  rw [le_div_iff₀ hp, sub_mul, div_mul_cancel₀ _ hp.ne']
  exact (Nat.self_sub_floor_lt_one (x * N)).le

def proxy {m : ℕ} (N : ℕ) (D : Dict n w) (a : Fin w → Fin m) (i : Fin n) : ℝ :=
  ∑ k, (D i k).val * ((a k).val / (N : ℝ))

/-- The rounding error is at most w/N in the supremum norm, irrespective of q. -/
theorem encode (D : Dict n w) (a : Coef w) {t : ℝ} (ht : 0 ≤ t)
    (hu : t ≤ (s : ℝ) * q) (hq : 0 < q) (hN : 0 < N) :
    ∃ b : Fin w → Fin (bins s N * q), dist (t • readout D a) (proxy N D b) ≤ w / (N : ℝ) := by
  choose b hb hu' using fun k ↦ round_down hq hN (mul_nonneg ht (a k).property.1)
    (mul_le_mul hu (a k).property.2 (a k).property.1 (by positivity))
  refine ⟨b, (dist_pi_le_iff (by positivity)).mpr (fun i ↦ ?_)⟩
  rw [Real.dist_eq, Pi.smul_apply, smul_eq_mul, readout, proxy, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h (k : Fin w) : |t * ((D i k).val * (a k).val) -
      (D i k).val * ((b k).val / (N : ℝ))| ≤ 1 / (N : ℝ) := by
    rw [mul_left_comm t, ← mul_sub,
      abs_of_nonneg (mul_nonneg (D i k).property.1 (hb k))]
    exact (mul_le_of_le_one_left (hb k) (D i k).property.2).trans (hu' k)
  simpa [div_eq_mul_inv] using Finset.sum_le_card_nsmul Finset.univ _ (1 / (N : ℝ))
    (fun k _ ↦ h k)

end FixedXC.Library.Packing
