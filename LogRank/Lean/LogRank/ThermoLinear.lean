module

public import LogRank.ThermoPositive

/-! The leading creation term uses the occupation load without a dyadic partition. -/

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

theorem Run.linear_cost (x : Run M w ρ κ g d m r ε) (hs : Valid σ)
    (Q : FieldOf I) :
    vsq d (fun i => ((σ i * √(κ i) : ℝ):ℂ) • part i Q) ≤
      48^2 * (sqMean d Q + Brook.load d g Q) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (sqMean_nn _)) (sq_nonneg _))
  rw [vsq,Brook.load,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hb : (σ i * √(κ i))^2 ≤ 48^2 * g i := by
    rw [mul_pow,Real.sq_sqrt (x.pos i).le]
    have hz := pow_le_pow_left₀ (hs.pos i).le (hs i).2 2
    refine (mul_le_mul_of_nonneg_right hz (x.pos i).le).trans ?_
    linarith only [x.split i,x.load i,x.nonneg i]
  rw [← bracket_self,bracket_smul_left,bracket_smul_right,bracket_self,← mul_assoc,
    ← sq,← mul_assoc ((48:ℝ)^2)]
  exact mul_le_mul_of_nonneg_right hb (sqMean_nn _)

theorem Run.leading (x : Run M w ρ κ g d m r ε) (hs : Valid σ) (hq : Within d Q)
    (hw : ∀ i, Within (d-1) (H i)) :
    |bracket d Q (raiseOne (fun i => (σ i:ℂ) • H i))| ≤
      48 * √(sqMean d Q + Brook.load d g Q) * √(∑ i, (κ i)⁻¹ * sqMean d (H i)) := by
  let Y (i : I) := ((√(κ i))⁻¹ : ℝ) • H i
  have hy : vsq d Y = ∑ i, (κ i)⁻¹ * sqMean d (H i) :=
    sum_congr rfl fun i _ => sqMean_normalized _ (x.pos i) _
  rw [← hy,raiseOne,bracket_sum_right]
  refine le_trans ?_ (fire_pair_bound (Y := Y) (by norm_num) (x.linear_cost hs Q))
  apply le_of_eq
  apply congrArg abs
  have hd := x.deg
  refine sum_congr rfl fun i _ => ?_
  have he : Y i = (((√(κ i))⁻¹ : ℝ) : ℂ) • H i := by
    funext z
    exact Complex.real_smul
  rw [he,← part_adjoint i hq ((hw i).smul _) le_rfl (by omega),
    bracket_smul_right,bracket_smul_left,bracket_smul_right,mul_assoc,
    mul_inv_cancel_left₀ (Real.sqrt_pos.mpr (x.pos i)).ne']

theorem Run.fire_le (x : Run M w ρ κ g d m r ε) (hs : Valid σ)
    (hq : Within d Q) (hw : ∀ i, Within (d-1) (H i)) :
    |bracket d Q (fire M d w (nozzle r σ) σ H)| ≤
      64 * √(sqMean d Q + Brook.load d g Q) * √(∑ i, (κ i)⁻¹ * sqMean d (H i)) := by
  have hu := x.positive hs hq hw
  have hv := x.leading hs hq hw
  rw [bracket_sub_right] at hu
  have hs' : ε/16 ≤ 16 := by linarith only [x.small]
  have h' := (abs_add_le _ _).trans (add_le_add hu hv)
  rw [sub_add_cancel,← add_mul,← add_mul] at h'
  exact h'.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith only [hs']) (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _))

end LogRank.Thermo
