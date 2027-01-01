import MosaicCharacter
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

namespace KSMosaic
open Finset

variable {K : Type} [Field K] [CharZero K] {r d : ℕ}

def forward (U : Roots K r d) (e : Fin d) (i : Fin r) : K :=
  (U.u i)^e.val

def reverse (U : Roots K r d) (e : Fin d) (i : Fin r) : K :=
  (r : K)⁻¹ * ((U.u i)^e.val)⁻¹

theorem dual_left (U : Roots K r d) (hr : 0 < r) (e : Fin d) :
    ∑ i : Fin r, reverse U e i * forward U e i = 1 := by
  have h (i : Fin r) : reverse U e i * forward U e i = (r : K)⁻¹ := by
    dsimp [reverse,forward]
    rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (U.nz i)), mul_one]
  simp_rw [h]
  have n : (r : K) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  simp [n]

omit [CharZero K] in
theorem dual_right (U : Roots K r d) (i j : Fin r) :
    (∑ e : Fin d, forward U e i * reverse U e j) =
        if i = j then (d : K) / r else 0 := by
  calc
    _ = (r : K)⁻¹ * (∑ e : Fin d, (U.u i)^e.val / (U.u j)^e.val) := by
      rw [mul_sum]
      refine sum_congr rfl (fun e _ => ?_)
      dsimp [forward, reverse]
      rw [div_eq_mul_inv, mul_left_comm]
    _ = _ := by rw [characters]; split <;> simp [div_eq_mul_inv, mul_comm]

end KSMosaic
