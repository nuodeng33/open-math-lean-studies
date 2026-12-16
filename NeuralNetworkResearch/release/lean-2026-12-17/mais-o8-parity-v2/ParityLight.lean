import ParityConstant

/-! A light step is a witness that all wrong-labelled gates are shut.
Over a short clock block this controls every subsequent OR prior wrong
activation directly, not by dropping one power of a large coefficient in
Young's inequality. -/
noncomputable section
namespace MAIS.CoinLine.Parity
open Finset Mixed Real

variable {η M₀ K W k M s σ T : ℝ} {Y : ℕ → State} {i j l r : ℕ} {S : State}

theorem light_cap (hs : Align s S) (hR : R S < runway) : Capped s S 0 := by
  by_contra hn
  have h := wrong_mass hs hn
  unfold runway at hR
  linarith [fee_pos]

attribute [local irreducible] live

theorem light_margin (hR : R S < runway) {v : Site} (hv : v ∈ live L (u S)) :
    1/2 ≤ label v * f S (x v) := by
  by_contra! ht
  have hb : β S v < runway := lt_of_le_of_lt
    (single_le_sum (f:=β S) (fun j _ => (β_pos S j).le) hv) hR
  have hex : exp (label v * f S (x v)) ≤ 2 := by
    have hu := add_one_le_exp (-(label v * f S (x v)))
    rw [Real.exp_neg] at hu
    have hq : 1/2 ≤ 1/exp (label v * f S (x v)) := by rw [one_div (exp _)];linarith
    linarith [(le_div_iff₀ (exp_pos _)).mp hq]
  unfold β Mixed.residual runway unitFee at hb
  have hu := weight_lb input.2.2.2.1.le v
  unfold minWeight at hu
  rw [div_lt_iff₀ (by positivity)] at hb
  have hn : 0 ≤ eps / (L:ℝ)^2 := div_nonneg input.2.2.1.le (sq_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left hex hn,hb,hu,hn]

theorem light_pay (hs : Align s S) (hR : R S < runway) : R S/2 ≤ a S*G S := by
  have ht := light_cap hs hR
  rw [G,R,Finset.mul_sum,Finset.sum_div]
  apply sum_le_sum
  intro v hv
  have hu := light_margin hR hv
  rw [active_margin hs hv] at hu
  have hq : 1/2 ≤ a S*(label v * g (u S) v) := by
    rw [hs.2];linarith only [hu]
  change β S v/2 ≤ a S*(β S v*label v*g (u S) v)
  linarith only [mul_le_mul_of_nonneg_left hq (β_pos S v).le]

theorem small_wrong (hs : Align s S) (h : Capped s S T) (ht : 0 ≤ T) (hb : |a S| ≤ M) :
    -(M*T)*R S ≤ a S*G S := by
  have hu : -(T*R S) ≤ s*G S := by
    rw [P_diff hs.1]
    linarith only [P_nn s S,wrong_upper ht h]
  rw [hs.2]
  linarith only [mul_le_mul_of_nonneg_left hu (abs_nonneg (a S)),
    mul_le_mul_of_nonneg_right hb (mul_nonneg ht (R_nn S))]

theorem flat_wrong (h : Flat σ M s Y l r) (he : 0 < η) (hy : motion η Y)
    (hi : l ≤ i) (hi' : i < r) (hj : l ≤ j) (hj' : j < r) (hr : R (Y j) < runway)
    (hM : 0 < M) (hw : 0 ≤ W) (hu : 2000000*W*η*(meter Y r-meter Y l) ≤ 1) :
    -(M^2*R (Y i)) ≤ bonus W (Y i) := by
  have hm := sub_nonneg.mpr (meter_mono Y (hi.trans hi'.le))
  have hc : Capped s (Y i) (2000000*(η*M*(meter Y r-meter Y l))) := by
    intro v hv
    linarith only [light_cap (h.band j hj hj').1 hr v hv,
      (abs_le.mp (h.travel2 he hy hi hi'.le hj hj'.le v)).2]
  have hh := small_wrong (h.band i hi hi').1 hc (by positivity) (h.band i hi hi').2.2
  unfold bonus
  linarith only [sq_nonneg (G (Y i)),mul_le_mul_of_nonneg_left hh hw,
    mul_le_mul_of_nonneg_right hu (mul_nonneg (sq_nonneg M) (R_nn (Y i)))]

end MAIS.CoinLine.Parity
