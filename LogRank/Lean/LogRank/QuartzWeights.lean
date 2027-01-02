module

public import LogRank.QuartzCount
public import LogRank.DetectorPowers

/-! Bound each nonempty layer by its relative number of supports. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Quartz

open Finset Real Match Matrix
variable {g m p j a : ℕ} {I : Finset (Fin g)}

private theorem relative_size (hg : 128*I.card ≤ g) (p j : ℕ) :
    ((layer I p j).card : ℝ) * (g.choose j : ℝ)⁻¹ ≤ (1/64:ℝ)^j := by
  have hh : (layer I p j).card * 64^j ≤ g.choose j := by
    apply (Nat.mul_le_mul_right _ (layer_count I p j)).trans
    rw [Nat.mul_assoc,← mul_pow,Nat.mul_comm]
    exact ratio hg j
  have hh' : ((layer I p j).card : ℝ) ≤ (1/64:ℝ)^j * g.choose j := by
    rw [_root_.one_div_pow,one_div,← div_eq_inv_mul,le_div_iff₀ (by positivity)]
    exact_mod_cast hh
  by_cases hz : (g.choose j : ℝ) = 0
  · rw [hz,_root_.inv_zero,mul_zero]
    positivity
  apply (mul_le_mul_of_nonneg_right hh' (by positivity : 0 ≤ (g.choose j : ℝ)⁻¹)).trans_eq
  rw [mul_assoc,mul_inv_cancel₀ hz,mul_one]

private theorem layer_weight (hg : 128*I.card ≤ g) (hj : a ≤ j) (p : ℕ) :
    ((layer I p j).card : ℝ)^2 * ((g.choose j : ℝ)⁻¹^2 * (2^j * exp (a:ℝ))) ≤
      (1/512:ℝ)^a := by
  have h₁ : exp (a:ℝ) ≤ (4:ℝ)^j := by
    calc
      _ ≤ exp ((j:ℝ)*1) := by rw [mul_one]; exact exp_le_exp.mpr (by exact_mod_cast hj)
      _ ≤ _ := by
        rw [exp_natCast_mul]
        exact pow_le_pow_left₀ (exp_pos _).le Compression.exp_unit_bound _
  rw [← mul_assoc,← mul_pow]
  apply (mul_le_mul (pow_le_pow_left₀ (by positivity) (relative_size hg p j) 2)
    (mul_le_mul_of_nonneg_left h₁ (by positivity)) (by positivity) (by positivity)).trans
  rw [← pow_mul,Nat.mul_comm j 2,pow_mul,← mul_pow,← mul_pow,
      show ((1/64:ℝ)^2 * (2*4)) = 1/512 by norm_num]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hj

variable {H L : Type} [Fintype H] [Fintype L]
    {v : H → ℝ} {w : L → ℝ} {E : Matrix H L ℝ}

theorem layer_bound (hv : v ⬝ᵥ v = 1) (hw : w ⬝ᵥ w = 1)
    (he : Eᵀ *ᵥ v = 0) (hf : E *ᵥ w = 0)
    (hE : Contract Eᵀ) (hS : mMass E ≤ (a:ℝ))
    (hg : 128*I.card ≤ g) (hp : a ≤ I.card - p) (j : ℕ) :
    mass (fun z => ∑ x ∈ layer I p j, summand v w E I x z) ≤ (1/512:ℝ)^a := by
  by_cases h : layer I p j = ∅
  · simp only [h,sum_empty,mass,dotProduct,zero_mul,sum_const_zero]
    positivity
  obtain ⟨x,hx⟩ := ne_empty_iff_nonempty.mp h
  obtain ⟨hx',hj⟩ := mem_filter.mp hx
  have h₁ := hp.trans ((support_card hx').1.trans_eq hj)
  apply le_trans _ (layer_weight hg h₁ p)
  apply mass_sum_le
  intro y hy
  rw [mass_summand,← (mem_filter.mp hy).2]
  exact sym_residual_le hv hw he hf hE hS _

end LogRank.Quartz
