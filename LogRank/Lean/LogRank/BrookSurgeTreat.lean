module

public import LogRank.BrookSurgeNorm

/-! Each extra leaf costs a factor at most one quarter in squared norm. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Real Matrix Jet Compression
open scoped Classical
variable {I J H : Type} [Fintype I] [Fintype J] [Fintype H] {d k m n : ℕ}

namespace SourceProof
variable {X : I → FieldOf I} {F : FieldOf I} {τ : I → ℝ} {r : ℝ}

theorem joint_derivatives (hx : ∀ i, Within k (X i))
    (hf : Within m F) (hk : k+m ≤ d) (n : ℕ) :
    joint d (fun z : I × Tape I n => wordPart z.2 (X z.1)) F ≤
      (d:ℝ)^n * joint d X F := by
  rw [joint, joint, vsq, vsq, Fintype.sum_prod_type, mul_sum]
  refine sum_le_sum fun i _ => ?_
  apply (wordPart_mul_le n (hx i) hf hk).trans
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (Nat.cast_le.mpr (by omega : k ≤ d)) n) (sqMean_nn _)

omit [Fintype I] in
theorem product_scale (hτ : ∀ i, τ i ^ 2 ≤ (2/r)^2) (s : Tape I n) :
    (∏ j, τ (s j))^2 ≤ ((2/r)^2)^n := by
  rw [← prod_pow]
  refine (prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun j _ => hτ (s j))).trans_eq ?_
  rw [prod_const,card_univ,Fintype.card_fin]

theorem geometric_step (hr : 1024 * (d:ℝ) ≤ r^2) (hp : 0 < r) (n : ℕ) :
    (64:ℝ)^n * (((2/r)^2)^n * (d:ℝ)^n) ≤ (1/4:ℝ)^n := by
  rw [← mul_pow, ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  field_simp
  linarith only [hr]

theorem joint_treat (hx : ∀ i, Within k (X i))
    (hf : Within m F) (hk : k+m ≤ d) (hr : 1024 * (d:ℝ) ≤ r^2) (hp : 0 < r)
    (hτ : ∀ i, τ i ^ 2 ≤ (2/r)^2) {A : BranchMap I n} (ha : Cost A (64^n)) :
    joint d (treat A τ X) F ≤ joint d X F / 4^n := by
  let U (z : I × Tape I n) := wordPart z.2 (X z.1)
  let c (z : I × Tape I n) := ∏ j, τ (z.2 j)
  have he : treat A τ X = (fun o => ∑ z, (A o z:ℂ) • ((c z:ℂ) • U z)) := by
    funext o
    simp only [treat, Fintype.sum_prod_type, c, U, smul_smul, Complex.ofReal_mul]
  rw [he]
  refine (joint_matrix ha d (fun z => (c z:ℂ) • U z) F).trans ?_
  have hc (z : I × Tape I n) : (c z)^2 ≤ ((2/r)^2)^n := product_scale hτ z.2
  have h₁ := (joint_scaled hc d U F).trans
    (mul_le_mul_of_nonneg_left (joint_derivatives hx hf hk n) (by positivity))
  refine (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (64:ℝ)^n)).trans ?_
  rw [← mul_assoc _ ((d:ℝ)^n), ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (geometric_step hr hp n) (joint_nn _ _ _)).trans_eq ?_
  rw [div_pow,one_pow,one_div,div_eq_mul_inv,mul_comm]

variable {M : Matrix I (I × I) ℝ} {w : I → ℝ}

theorem joint_shift (hx : ∀ i, Within k (X i)) (hf : Within m F) (hk : k+m ≤ d)
    (hr : 1024 * (d:ℝ) ≤ r^2) (hp : 0 < r) (hτ : ∀ i, τ i ^ 2 ≤ (2/r)^2)
    (hm : Cost M 16) (hw : ∀ i, |w i| ≤ 1) :
    joint d (shift M d w τ X) F ≤ 4 * joint d X F :=
  joint_series d (d+1) F (joint_nn _ _ _)
    (fun n => treat (invChain M w n) τ X)
    (fun n => joint_treat hx hf hk hr hp hτ (invChain_cost hm hw n))

theorem joint_lift_sum (hx : ∀ i, Within k (X i)) (hf : Within m F) (hk : k+m ≤ d)
    (hr : 1024 * (d:ℝ) ≤ r^2) (hp : 0 < r) (hτ : ∀ i, τ i ^ 2 ≤ (2/r)^2)
    (hm : Cost M 16) :
    joint d (fun o => ∑ n ∈ range d, ((↑((n+1).factorial:ℝ) : ℂ))⁻¹ •
      treat (chain M n) τ X o) F ≤ 4 * joint d X F := by
  refine joint_series d d F (joint_nn _ _ _) (fun n o =>
    ((↑((n+1).factorial:ℝ) : ℂ))⁻¹ • treat (chain M n) τ X o) ?_
  intro n
  have hfac : 1 ≤ ((n+1).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hc (_ : I) : (((n+1).factorial:ℝ)⁻¹)^2 ≤ 1 :=
    pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hfac)
  simp only [← Complex.ofReal_inv]
  refine (joint_scaled hc _ _ _).trans ?_
  rw [one_mul]
  exact joint_treat hx hf hk hr hp hτ
    ((chain_cost hm n).weaken (pow_le_pow_left₀ (by norm_num) (by norm_num) n))

end SourceProof

end LogRank.Square.Fast.Brook
