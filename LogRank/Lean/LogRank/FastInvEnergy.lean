module

public import LogRank.FastInvSize
public import LogRank.FastInvAverage

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {Z : Type} [Fintype Z] {d k s : ℕ} {a : ℝ} {f : Coef Z d} {H : Op Z d}

theorem energy_le (hk : k+k = d) (hf : en f ≤ 1) :
    energy (speed d) (1 : Op Z d) f k d ≤ budget d := by
  have hi : Moment.Contractive (1 : Op Z d) := by intro x; simp [Moment.test]
  let U := liftT (speed d) (1 : Op Z d) f k
  have hb := radix_pos d
  have hv : en U ≤ radix d ^ (23*k+2*d) := by
    rw [pow_add]
    apply lift_en_bound (by omega) (by positivity)
    intro j hj
    exact (read_budget (by omega : j ≤ d) hi f).trans (mul_le_of_le_one_right (by positivity) hf)
  have he : (fun g => poly U g * poly U g) = poly (place U finSumFinEquiv) :=
    (funext (poly_prod finSumFinEquiv U U)).symm
  change sqMean d (fun g => poly U g * poly U g) ≤ _
  rw [he]
  apply (poly_le hk.le _).trans
  rw [place_en]
  apply (mul_le_mul (fac_le hk.le le_rfl) (pow_le_pow_left₀ (en_nn _) hv 2)
    (sq_nonneg _) (by positivity)).trans
  rw [← pow_mul,← pow_add]
  exact pow_le_pow_right₀ (radix_ge d) (show d+(23*k+2*d)*2 ≤ 50*d by omega)

theorem energy_ge (hs : s ≤ k) (hk : k ≤ d) (H : Op Z d) (f : Coef Z d) :
    en (read H f s) ^ 2 ≤ energy (speed d) H f k d := by
  let U := liftT (speed d) H f k
  have hh : en (read H f s) ≤ sqMean d (poly U) := by
    rw [poly_pair hk U (liftT_inv _ _ _ _)]
    exact (lift_en_lower hs H f).trans (le_mul_of_one_le_left (en_nn _) (fac_one _))
  exact (pow_le_pow_left₀ (en_nn _) hh 2).trans (sqMean_fourth (poly U))

theorem output_le (hk : k+k = d) (ha : 0 ≤ a)
    (hq : ∀ s ≤ d, en (read H (concat f f) s) ≤ radix d ^ (12*d) * a) :
    sqMean d (output (speed d) H f k) ≤ budget d * a := by
  have hb := radix_pos d
  let V := liftT (speed d) H (concat f f) (k+k)
  have hv : en V ≤ radix d ^ (23*d) * (radix d ^ (12*d) * a) := by
    unfold V
    rw [hk]
    exact lift_en_bound le_rfl (by positivity) hq
  unfold output
  rw [sqMean_smul]
  apply (mul_le_of_le_one_left (sqMean_nn _) (lead_le k)).trans
  apply (poly_le hk.le V).trans
  apply (mul_le_mul (fac_le hk.le le_rfl) hv (en_nn _) (by positivity)).trans
  rw [← mul_assoc,← mul_assoc,← pow_add,← pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (radix_ge d)
    (show d+23*d+12*d ≤ 50*d by omega)) ha

theorem read_square_budget (hk : s ≤ d) (hf : en f ≤ 1) :
    en (read (1 : Op Z d) (concat f f) s) ≤ radix d ^ (2*d+1) := by
  have hi : Moment.Contractive (1 : Op Z d) := by intro x; simp [Moment.test]
  have hh : en (concat f f) ≤ radix d :=
    (concat_cost f f).trans ((mul_le_of_le_one_right (by positivity)
      ((mul_le_of_le_one_right (en_nn _) hf).trans hf)).trans
        (by unfold radix; linarith [Nat.cast_nonneg (α := ℝ) d]))
  apply (read_budget hk hi _).trans
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_left hh (by have := radix_pos d; positivity)

end LogRank.Square.Fast
