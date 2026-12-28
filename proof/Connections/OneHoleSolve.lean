module

public import Connections.OneHoleSign
public import Connections.OneHoleMean

/-! Assemble the two square-root calculations into the original five-gate model. -/

public section

namespace MultiplicationBudget.OneHole
open Polynomial
noncomputable section

private theorem residual_fits {J R : ℝ[X]} (d : Data J R)
    (hd : J.natDegree ≤ 10) (lc : J.coeff 10 = 1) (hr : R.natDegree ≤ 9) :
    ∃ K : ℝ[X], Fits d.a d.b K ∧ Fits d.a d.b (J + C d.u * R - K^2) := by
  let k : Terms := ⟨1,d.c₁,d.c₂,d.c₃,d.c₄,d.c₅⟩
  let W := J + C d.u * R - k.poly^2
  have degR : (C d.u * R).natDegree ≤ 9 := (natDegree_mul_le ..).trans (by simpa using hr)
  have bound : W.natDegree ≤ 10 := (natDegree_sub_le ..).trans
    (max_le ((natDegree_add_le ..).trans (max_le hd (by omega))) k.deg2)
  have formula (i : ℕ) (lo : 3 ≤ i) (hi : i ≤ 10) :
      W.coeff i = J.coeff i + d.u * R.coeff i - k.row i := by
    unfold W
    rw [coeff_sub, coeff_add, coeff_C_mul, k.square i lo hi]
  have small : W.natDegree ≤ 4 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i high
    by_cases large : 10 < i
    · exact coeff_eq_zero_of_natDegree_lt (bound.trans_lt large)
    have low : i ≤ 10 := le_of_not_gt large
    rw [formula i (by omega) low]
    interval_cases i <;> simp only [k,Terms.row]
    · rw [d.row5]; ring
    · rw [d.row6]; ring
    · rw [d.row7]; ring
    · rw [d.row8]; ring
    · rw [d.row9]; ring
    · rw [lc, coeff_eq_zero_of_natDegree_lt (show R.natDegree < 10 by omega)]; ring
  refine ⟨k.poly, k.fit ?_, show Fits d.a d.b W from ⟨by omega, ?_⟩⟩
  · change d.c₂ = d.a * d.c₁ + d.b * 1
    rw [mul_one]; exact d.hole
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : W.natDegree < 5), mul_zero, add_zero,
        formula 3 (by decide) (by decide), formula 4 (by decide) (by decide)]
    simp only [k,Terms.row]
    linear_combination d.rem

/-- A monic degree-20 target whose ninth residual coefficient is nonzero
has an exact real five-gate program. -/
theorem solve {y J : ℝ[X]} (hd : J.natDegree ≤ 10) (lc : J.coeff 10 = 1)
    (hr : (J^2-y).natDegree ≤ 9) (nonzero : (J^2-y).coeff 9 ≠ 0) :
    Computes (inputs ℝ) 5 y := by
  obtain ⟨d⟩ := data_exists J (J^2-y) nonzero
  obtain ⟨K,hk,hw⟩ := residual_fits d hd lc hr
  obtain ⟨M,N,hm,hn,he⟩ := represent_root hd lc d.sign
  exact five_products d.pos hk hw hm hn he

end
end MultiplicationBudget.OneHole
