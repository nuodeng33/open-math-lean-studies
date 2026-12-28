module

public import LogRank.ParityBiasAverage

/-! Price each column by its colliding leaves and combine the estimates
before taking the signed grid moment. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ParityGrid

open Finset Grid Signal FourTree LogRank.Positive
variable {t n q u : ℕ}

def collisionFactor (c : Rows t n q) (i : Fin t) : ℝ :=
  if 2 * (overlap c i).card ≤ 3^n then 1 else 2

theorem collisionFactor_nonneg (c : Rows t n q) (i : Fin t) : 0 ≤ collisionFactor c i := by
  unfold collisionFactor
  split <;> norm_num

theorem collisionFactor_bound (c : Rows t n q) (w : Word n q) (i : Fin t) :
    2 * |bias (pinned c w i)| ≤ collisionFactor c i := by
  unfold collisionFactor
  split
  next h =>
    have h' : (2:ℝ) * (overlap c i).card ≤ 3^n := by exact_mod_cast h
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 3^n)
    linarith only [h',pinned_influence c w i]
  next => linarith only [bias_le (pinned c w i)]

theorem collisionFactor_power (c : Rows t n q) (ht : t ≤ 3^n*u) (i : Fin t) :
    (collisionFactor c i)^t ≤ ((4:ℝ)^u)^(overlap c i).card := by
  unfold collisionFactor
  split
  next => rw [one_pow]; exact one_le_pow₀ (one_le_pow₀ (by norm_num))
  next h =>
    have hl : t ≤ 2*(u*(overlap c i).card) := by
      exact ht.trans ((Nat.mul_le_mul_right u (le_of_not_ge h)).trans_eq (by ring))
    rw [show (4:ℝ) = 2^2 by norm_num,← pow_mul,← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) hl

theorem productMean_bound (c : Rows t n q) :
    (2:ℝ)^t * |productMean (address n q) c| ≤ ∏ i, collisionFactor c i := by
  let g (w : Word n q) := ∏ i, bias (pinned c w i)
  have hg (w : Word n q) : |(2:ℝ)^t * g w| ≤ ∏ i, collisionFactor c i := by
    have h := prod_le_prod₀ (s := univ)
      (fun i _ => mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (abs_nonneg (bias (pinned c w i))))
      (fun i _ => collisionFactor_bound c w i)
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] at h
    rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 2^t)]
    simpa only [g,abs_prod] using h
  rw [productMean_pinned,← abs_of_nonneg (by positivity : (0:ℝ) ≤ 2^t),← abs_mul,
    ← avg_mul_left]
  apply abs_le.mpr
  constructor
  · exact (avg_const (Word n q) (-(∏ i, collisionFactor c i))).symm.le.trans
      (avg_le fun w => (abs_le.mp (hg w)).1)
  exact (avg_le fun w => (abs_le.mp (hg w)).2).trans (avg_const (Word n q) _).le

theorem mean_collision (c : Rows t n q) (ht : t ≤ 3^n*u) :
    (2:ℝ)^(t*t) * (productMean (address n q) c)^t ≤ ((4:ℝ)^u)^(hits c) := by
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 2^(t*t)),abs_pow,pow_mul,← mul_pow]
  apply (pow_le_pow_left₀ (by positivity) (productMean_bound c) t).trans
  rw [← prod_pow,hits,← prod_pow_eq_pow_sum]
  exact prod_le_prod₀ (fun i _ => pow_nonneg (collisionFactor_nonneg c i) _)
    (fun i _ => collisionFactor_power c ht i)

end LogRank.ParityGrid
