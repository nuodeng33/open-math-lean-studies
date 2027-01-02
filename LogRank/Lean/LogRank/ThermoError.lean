module

public import LogRank.ThermoPositive

/-! An error bound with the same field on both sides of the pairing. -/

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

theorem Run.start_cost (x : Run M w ρ κ g d m r ε) (hs : Valid σ)
    (hb : ∀ i, (b i)^2 ≤ 8 * κ i * g i) (Q : FieldOf I) :
    (∑ i, (κ i)⁻¹ * sqMean d (start (b/σ) Q i)) ≤
      16^2 * (sqMean d Q + Brook.load d g Q) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (sqMean_nn _)) (sq_nonneg _))
  rw [Brook.load,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hp := x.pos i
  have ho := x.nonneg i
  have hh : (κ i)⁻¹ * (b i / σ i)^2 ≤ 16^2 * g i := by
    rw [inv_mul_le_iff₀ hp,div_eq_mul_inv,mul_pow]
    have hx := pow_le_pow_left₀ (inv_pos.mpr (hs.pos i)).le (hs.inv i) 2
    refine (mul_le_mul (hb i) hx (sq_nonneg _) (by positivity)).trans ?_
    linarith only [mul_nonneg hp.le ho]
  rw [start,Pi.div_apply,← bracket_self,bracket_smul_left,bracket_smul_right,
    bracket_self,← mul_assoc (b i / σ i),← sq,← mul_assoc,← mul_assoc ((16:ℝ)^2)]
  exact mul_le_mul_of_nonneg_right hh (sqMean_nn _)

omit [Fintype I] in
private theorem scalar {E X : ℝ} (he : 0 ≤ E) (hp : 0 ≤ ε)
    (hx : X ≤ 16^2*E) : ε/16 * √E * √X ≤ ε*E := by
  refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hx) (by positivity :
    0 ≤ ε/16 * √E)).trans_eq ?_
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 16)]
  calc
    _ = ε*(√E)^2 := by ring
    _ = _ := by rw [Real.sq_sqrt he]

theorem Run.error (x : Run M w ρ κ g d m r ε) (hs : Valid σ)
    (hb : ∀ i, (b i)^2 ≤ 8 * κ i * g i) (hq : Within d Q) :
    |bracket d Q (fire M d w (nozzle r σ) σ (start (b/σ) Q) - countOp b Q)| ≤
      ε * (sqMean d Q + Brook.load d g Q) := by
  have hu : raiseOne (fun i => (σ i:ℂ) • start (b/σ) Q i) = countOp b Q := by
    rw [raiseOne,countOp]
    refine sum_congr rfl fun i _ => ?_
    rw [start,start,Pi.div_apply,smul_smul,← Complex.ofReal_mul,
      mul_div_cancel₀ _ (hs.pos i).ne']
  rw [← hu]
  refine (x.positive hs hq (H := start (b/σ) Q) (fun i => (hq.part i).smul _)).trans ?_
  exact scalar (add_nonneg (sqMean_nn _) (nonneg_load x.rho x.load)) x.err.le
    (x.start_cost hs hb Q)

end LogRank.Thermo
