module

public import LogRank.GraftGrid

/-! Mesh size, rounding scale and total exceptional mass. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Graft

open Finset Matrix Moment Real PaneFlow
open scoped Classical

variable {X H Y : Type} [Fintype H] [Fintype Y]
  {K m n : ℕ} {x : X → H → ℝ} {U W : Finset X} {S : Y → Matrix H (Fin m) ℝ}

set_option exponentiation.threshold 70000

theorem four_le {K : ℕ} (hK : 10^10 ≤ K) : 4 ≤ (K:ℝ) := by
  exact_mod_cast (show (4:ℕ) ≤ K by omega)

theorem rounding_cost {k r : ℝ} (hk : 4 ≤ k) (hr : 0 < r) (h : r ≤ k^3000) :
    k^4 / r * (r / (k^8000)^2) ≤ 1 / r^2 := by
  have hp : 1 ≤ k := by linarith
  have ht : 0 < k := by linarith
  have he : k^4 * r^2 ≤ (k^8000)^2 := by
    apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le h 2)
      (by positivity : 0 ≤ k^4))
    rw [← pow_mul,← pow_add,← pow_mul]
    exact pow_le_pow_right₀ hp (by decide)
  rw [div_mul_div_comm,div_le_div_iff₀ (by positivity) (by positivity)]
  exact (show k^4 * r * r^2 = r * (k^4 * r^2) by ring).trans_le
    ((mul_le_mul_of_nonneg_left he hr.le).trans_eq (by ring))

theorem floor_cost {k r : ℝ} (hk : 4 ≤ k) (hr : 0 < r) (h : r ≤ k^3000) :
    k^4 / k^64000 ≤ 1 / r^2 := by
  have hp : 1 ≤ k := by linarith
  have ht : 0 < k := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le h 2)
    (by positivity : 0 ≤ k^4))
  rw [← pow_mul,← pow_add]
  exact pow_le_pow_right₀ hp (by decide)

private theorem grid_cost (hK : 10^10 ≤ K) (hmK : m ≤ K^3000) :
    (Fintype.card (Grid (K^8000) m) : ℝ) ≤ exp ((K:ℝ)^12000) := by
  have hk := four_le hK
  have hp : 1 ≤ (K:ℝ) := by linarith
  have hm : (m:ℝ) ≤ (K:ℝ)^3000 := by exact_mod_cast hmK
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Nat.cast_pow,
    Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_one]
  apply le_trans (pow_le_pow_left₀ (by positivity)
    (Real.add_one_le_exp (2 * (K:ℝ)^8000)) m)
  rw [← Real.exp_natCast_mul]
  apply Real.exp_le_exp.mpr
  apply le_trans (mul_le_mul_of_nonneg_right hm (by positivity))
  calc
    _ ≤ (K:ℝ)^3000 * ((K:ℝ) * (K:ℝ)^8000) := by
      gcongr
      linarith
    _ ≤ _ := by
      rw [← pow_succ',← pow_add]
      exact pow_le_pow_right₀ hp (by decide)

private theorem tail_cost {k : ℝ} (hk : 4 ≤ k) :
    exp 1 * exp (k^12000) * exp (k^50000) * exp (-(k^60000)) ≤ 1 := by
  have hp : 1 ≤ k := by linarith
  have he : 1 ≤ k^50000 := one_le_pow₀ hp
  have ha : k^12000 ≤ k^50000 := pow_le_pow_right₀ hp (by decide)
  have hb : 3 * k^50000 ≤ k^60000 := by
    apply (mul_le_mul_of_nonneg_right (show 3 ≤ k by linarith) (zero_le_one.trans he)).trans
    rw [← pow_succ']
    exact pow_le_pow_right₀ hp (by decide)
  rw [← exp_add,← exp_add,← exp_add,exp_le_one_iff]
  linarith only [he,ha,hb]

theorem grid_charge (hw : W ⊆ U) (hne : W.Nonempty)
    (hl : log ((U.card:ℝ) / W.card) ≤ (K:ℝ)^50000) (hK : 10^10 ≤ K)
    (hmK : m ≤ K^3000) :
    2 * ((Fintype.card (Grid (K^8000) m) : ℝ) *
      ((U.card:ℝ) * exp (-(K:ℝ)^60000))) ≤ W.card := by
  have hp := card_real hne
  have hu := card_real (hne.mono hw)
  have hv := (div_le_iff₀ hp).mp
    ((log_le_iff_le_exp (div_pos hu hp)).mp hl)
  have ht : 2 ≤ exp 1 := by linarith only [Real.add_one_le_exp 1]
  apply le_trans (mul_le_mul ht (mul_le_mul (grid_cost hK hmK)
    (mul_le_mul_of_nonneg_right hv (exp_pos _).le) (by positivity) (exp_pos _).le)
    (by positivity) (exp_pos _).le)
  apply le_trans _ (mul_le_of_le_one_left hp.le (tail_cost (four_le hK)))
  exact le_of_eq (by ring)

end LogRank.Graft
