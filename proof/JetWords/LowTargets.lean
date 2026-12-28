module
public import JetWords.ReadoutScale

@[expose] public section

/-! Recover the complete affine space of targets with vanishing high rows. -/
namespace JetWords.LowPlane
open Polynomial MultiplicationBudget
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

private theorem vanishes (x : ℝ) {n : ℕ} (hn : 0 < n) (h : powerRoot x n ≤ 0) :
    x = 0 := by
  have z := le_antisymm h (show 0 ≤ powerRoot x n from Real.rpow_nonneg (abs_nonneg x) _)
  have p := root_power x n hn
  rw [z,zero_pow hn.ne'] at p
  exact abs_eq_zero.mp p.symm

theorem central_polynomial (p : ℝ[X]) (hp : p.natDegree ≤ 5)
    (h3 : p.coeff 3 = 0) (h4 : p.coeff 4 = 0) (h5 : p.coeff 5 = 0) :
    Computes (inputs ℝ) 8 (X^56 + p) := by
  have e : X^56 + p = X^56 + p.coeff 2 • (X^2 : ℝ[X]) +
      p.coeff 1 • X + p.coeff 0 • (1 : ℝ[X]) := by
    ext i
    by_cases hi : i ≤ 5
    · interval_cases i <;>
        simp [coeff_X_pow, h3, h4, h5, coeff_one, coeff_X]
    · have hz := coeff_eq_zero_of_natDegree_lt (hp.trans_lt (lt_of_not_ge hi))
      have h0 : i ≠ 0 := by omega
      have h1 : i ≠ 1 := by omega
      have h2 : i ≠ 2 := by omega
      simp [coeff_X_pow, hz, h0, h1, h2, coeff_one, coeff_X]
  rw [e]
  exact monomial_low _ _ _

theorem LocalPair.all_low {t u t' u' : Block → ℝ} (pair : LocalPair t u t' u')
    (p : ℝ[X]) (hp : p.natDegree ≤ 5) :
    Computes (inputs ℝ) 8 (X^56 + p) := by
  let Y := X^56 + p
  have hdeg : Y.natDegree ≤ 56 :=
    natDegree_add_le_of_degree_le (by simp) (hp.trans (by decide))
  have cf (j : ℕ) (hj : 5 < j) : Y.coeff j = if j = 56 then 1 else 0 := by
    simp [Y, coeff_X_pow,coeff_eq_zero_of_natDegree_lt (hp.trans_lt hj)]
  have head : Centered Y := ⟨hdeg,by rw [cf 56 (by decide)];norm_num,
    by rw [cf 55 (by decide)];norm_num⟩
  by_cases hr : 0 < lowSize Y
  · refine pair.cover head hr ?_
    intro i
    have ce : higher Y i = 0 := by
      unfold higher
      rw [cf _ (by omega),ite_eq_right (by omega)]
    rw [ce,abs_zero]
    exact mul_nonneg (by unfold radius; positivity) (pow_nonneg (by positivity) _)
  have he : lowSize Y = size (p.coeff 5) (p.coeff 4) (p.coeff 3) := by
    simp [lowSize,Y,coeff_X_pow]
  rw [he] at hr
  have h := not_lt.mp hr
  have a := vanishes (p.coeff 5) (by decide : 0 < 51) ((le_max_left _ _).trans h)
  have b := vanishes (p.coeff 4) (by decide : 0 < 52)
    ((le_max_left _ _).trans ((le_max_right _ _).trans h))
  have c := vanishes (p.coeff 3) (by decide : 0 < 53)
    ((le_max_right _ _).trans ((le_max_right _ _).trans h))
  exact central_polynomial p hp c b a

#print axioms central_polynomial
#print axioms LocalPair.all_low
end
end JetWords.LowPlane
