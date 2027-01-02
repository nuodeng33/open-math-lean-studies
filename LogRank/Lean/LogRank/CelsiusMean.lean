module

public import LogRank.CelsiusExpand

/-! Diagonal squared means, using the constant term of each ordered derivative. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Celsius

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Brook

variable {I J : Type} [Fintype I] [Fintype J] {d k m n : ℕ}
    {F G : FieldOf I} {a b g : I → ℝ} {ρ : ℝ}

theorem bracket_tint_one (a : I → ℝ) (hf : Within k F) (hk : k ≤ d) :
    bracket d (tintField a F) 1 = bracket d F 1 := by
  refine hf.by_letter (fun n U => n ≤ d → bracket d (tintField a U) 1 = bracket d U 1)
    ?_ ?_ ?_ hk
  · exact fun _ _ _ => rfl
  · intro l U V _ _ hu hv hl
    rw [tint_add,bracket_add_left,bracket_add_left,hu hl,hv hl]
  intro l U i hu _ hl
  rw [tint_mul,tint_var,smul_mul_assoc,bracket_smul_left,
    creation_adjoint i (within_tint a hu) (Within.one 0) hl (Nat.zero_le _),
    creation_adjoint i hu (Within.one 0) hl (Nat.zero_le _),part_one,
    bracket_zero_right,bracket_zero_right,mul_zero]

theorem single_tint (a : I → ℝ) (hf : Within k F) (hk : k ≤ d) (hn : d ≤ n) :
    sqMean d (tintField a F) =
      ∑ p : Index I n, (fee p * (gain a p.2)^2) * (bracket d (sample p F) 1)^2 := by
  rw [single_expand (within_tint a hf) hk hn]
  refine sum_congr rfl fun p _ => ?_
  rw [sample_tint a p hf,bracket_smul_left,bracket_tint_one a (within_sample p hf) hk,
    mul_pow,mul_assoc]

omit [Fintype I] in
theorem gain_mono (hab : ∀ i, a i ^ 2 ≤ b i ^ 2) (w : Tape I n) :
    (gain a w)^2 ≤ (gain b w)^2 := by
  rw [gain,gain,← Finset.prod_pow,← Finset.prod_pow]
  have he (s : Finset (Fin n)) : (∏ i ∈ s, a (w i)^2) ≤ ∏ i ∈ s, b (w i)^2 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [prod_insert hi,prod_insert hi]
      exact mul_le_mul (hab _) ih (prod_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  exact he _

theorem tint_mono (hf : Within k F) (hk : k ≤ d) (hab : ∀ i, a i ^ 2 ≤ b i ^ 2) :
    sqMean d (tintField a F) ≤ sqMean d (tintField b F) := by
  rw [single_tint a hf hk le_rfl,single_tint b hf hk le_rfl]
  exact sum_le_sum fun p _ => mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (gain_mono hab p.2) (fee_nn p)) (sq_nonneg _)

theorem tint_gain (hf : Within k F) (hk : k ≤ d) (ha : ∀ i, 1 ≤ a i) :
    sqMean d F ≤ sqMean d (tintField a F) := by
  have hh (i : I) : (1:ℝ)^2 ≤ a i ^ 2 := pow_le_pow_left₀ zero_le_one (ha i) _
  simpa only [tint_one] using tint_mono (a := fun _ => 1) hf hk hh

theorem tint_contract (hf : Within k F) (hk : k ≤ d) (ha : ∀ i, |a i| ≤ 1) :
    sqMean d (tintField a F) ≤ sqMean d F := by
  have hh (i : I) : a i ^ 2 ≤ (1:ℝ)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (ha i) _
  simpa only [tint_one] using tint_mono (b := fun _ => 1) hf hk hh

end LogRank.Celsius
