module

public import LogRank.ThermoTint

/-! Spend a single heat interval on the whole inverse chain. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Thermo

open Real Finset Square Square.Fast Square.Fast.Brook
open scoped Classical
variable {I J V : Type} [Fintype I] [Fintype J] [Fintype V]
    {d h m : ℕ} {C : ℝ} {q : FieldOf I}
variable {M : Matrix I (I × I) ℝ} {w ρ κ g σ b : I → ℝ}
    {r ε a : ℝ} {Q : FieldOf I} {H : I → FieldOf I}
open Celsius

theorem within_fire {k : ℕ} (M : Matrix I (I × I) ℝ) (d : ℕ) (w σ : I → ℝ)
    (r : ℝ) (hw : ∀ i, Within k (H i)) :
    Within (k+1) (fire M d w (nozzle r σ) σ H) := by
  rw [fire_eq]
  refine (within_raiseOne (fun i => (hw i).smul _)).add (Within.sum _ fun n _ => ?_)
  exact (within_contractWord _ hw).mono (by omega)

omit [Fintype I] in
private theorem scalar {X Y Z : ℝ} (hx : 0 ≤ X) (hz : 0 ≤ Z) (ha : 0 < a)
    (hy : Y ≤ (1 + a⁻¹)*X) (h : X ≤ 64*√Y*√Z) :
    X ≤ 2^12 * (1 + a⁻¹) * Z := by
  rcases hx.eq_or_lt with hx|hx
  · rw [← hx]
    positivity
  have hu := h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hy) (by norm_num)) (Real.sqrt_nonneg _))
  have hv := pow_le_pow_left₀ hx.le hu 2
  rw [mul_pow,mul_pow,Real.sq_sqrt hz,Real.sq_sqrt (by positivity)] at hv
  apply le_of_mul_le_mul_right _ hx
  linarith only [hv]

theorem Run.fire_cool (x : Run M w ρ κ g d m r ε) (hs : Valid σ)
    (ha : 0 < a) (hw : ∀ i, Within (d-1) (H i)) :
    sqMean d (Celsius.heat (-a) g (fire M d w (nozzle r σ) σ H)) ≤
      2^12 * (1 + a⁻¹) * ∑ i, (κ i)⁻¹ * sqMean d (H i) := by
  let F := fire M d w (nozzle r σ) σ H
  have hd := x.deg
  have hf : Within d F := (within_fire M d w σ r hw).mono (by omega)
  let Y := heat (-a) g F
  have hy : Within d Y := within_heat _ _ hf
  have ht := x.fire_le hs (within_heat (-a) g hy) hw
  have he : bracket d (heat (-a) g Y) F = sqMean d Y := by
    rw [heat,tint_adjoint _ hy le_rfl hf]
    exact bracket_self d Y
  refine scalar (sqMean_nn _) (sum_nonneg fun i _ =>
    mul_nonneg (inv_pos.mpr (x.pos i)).le (sqMean_nn _)) ha (cool_load x.nonneg ha hy) ?_
  exact he.symm.le.trans ((le_abs_self _).trans ht)

end LogRank.Thermo
