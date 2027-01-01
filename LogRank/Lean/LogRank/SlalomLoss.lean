module

public import LogRank.SlalomRead

/-! Squared errors accumulate at most geometrically under the repeated contraction. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Slalom

open Finset Matrix Jet Moment Compression
open scoped Classical

variable {H L X : Type} [Fintype H] [Fintype L] [Fintype X]
    {v : X → H → ℝ} {w : X → L → ℝ}
    {S T : Matrix (H × L) (H × L) ℝ} {P : Matrix L L ℝ} {J G : Matrix H H ℝ}
    {m D e f a η ρ ε δ β : ℝ} {k : ℕ}

variable {x : L → ℝ} {y : H → ℝ}

private theorem one_letter (ht : Contractive T) (hx : en x = 1)
    (y z : H → ℝ) (c : ℝ) :
    en (c • pair y x - T *ᵥ pair z x) ≤
      2 * (c^2 * en (pair y x - T *ᵥ pair y x) + en (c • y - z)) := by
  apply (en_tri _ (T *ᵥ c • pair y x) _).trans
  rw [← mulVec_sub, mulVec_smul, ← smul_sub,
      show c • pair y x - pair z x = pair (c • y - z) x by
        ext; simp only [pair, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring]
  have h₁ : en (T *ᵥ pair (c • y - z) x) ≤ en (c • y - z) := by
    exact (ht _).trans_eq ((en_pair _ _).trans (by rw [hx,mul_one]))
  have he (u : H × L → ℝ) : en (c • u) = c^2 * en u := by
    rw [en, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, sq]
    rfl
  rw [he]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl h₁) (by norm_num)

theorem read_loss_step (ht : Contractive T) (hx : en x = 1) (y : H → ℝ)
    (J : Matrix H H ℝ) (k : ℕ) :
    en (pair y (mono x (k+1)) - read T J (k+1) y x) ≤
      2 * (en (pair y x - T *ᵥ pair y x) + en (pair y (mono x k) - read T J k y x)) := by
  let f : Word L k → H → ℝ := fun l i => read T J k y x (i,l)
  have h := sum_le_sum (s := univ) fun l _ => one_letter ht hx y (f l) (mono x k l)
  rw [← Finset.mul_sum, sum_add_distrib, ← Finset.sum_mul, ← en_sum, en_mono, hx,
    one_pow, one_mul] at h
  have he : (∑ l, en (mono x k l • y - f l)) =
      en (pair y (mono x k) - read T J k y x) := by
    simp only [en_sum, Fintype.sum_prod_type_right, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, pair, f, mul_comm]
  rw [he] at h
  refine le_trans (le_of_eq ?_) h
  rw [en_sum, sum_letter]
  apply sum_congr rfl
  intro l _
  rw [en_sum]
  apply sum_congr rfl
  rintro ⟨i,a⟩ _
  rw [Pi.sub_apply, Pi.sub_apply, read_succ, Pi.smul_apply, smul_eq_mul]
  change (y i * mono x (k+1) (Match.cons a l) - _)^2 = (mono x k l * (y i*x a) - _)^2
  rw [mono_cons, ← mul_assoc, mul_comm _ (mono x k l)]

theorem read_loss (ht : Contractive T) (hx : en x = 1) (y : H → ℝ)
    (J : Matrix H H ℝ) (k : ℕ) :
    en (pair y (mono x k) - read T J k y x) ≤
      2^k * (en (y-J *ᵥ y) + 2 * en (pair y x - T *ᵥ pair y x)) := by
  let e := en (pair y x - T *ᵥ pair y x)
  have hh (s : ℕ) : en (pair y (mono x s) - read T J s y x) + 2*e ≤
      2^s * (en (y-J *ᵥ y) + 2*e) := by
    induction s with
    | zero =>
      simp [en_sum, Fintype.sum_prod_type, pair, read_zero, mono]
    | succ n ih =>
      rw [pow_succ]
      unfold e at *
      linarith only [ih, read_loss_step ht hx y J n]
  exact (le_add_of_nonneg_right (mul_nonneg (by norm_num) (en_nn _))).trans (hh k)

end LogRank.Slalom
