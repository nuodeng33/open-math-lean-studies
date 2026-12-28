module

public import LogRank.PredictionTransfer

/-! Truncate a scalar polynomial at a logarithmic degree.
The first coefficient is bounded in terms of the size on a
short interval and the largest remaining coefficient. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Saddle

open Finset Polynomial
variable {n d k r : ℕ} {a b M : ℝ} {P : ℝ[X]}

def initial (P : ℝ[X]) (d : ℕ) : ℝ[X] := ∑ j ∈ range (d+1), C (P.coeff j) * X^j

theorem coeff_one (P : ℝ[X]) (hd : 0 < d) :
    (initial P d).coeff 1 = P.coeff 1 := by
  simp only [initial,finsetSum_coeff,coeff_C_mul_X_pow]
  rw [sum_ite_eq]
  simp [hd]

theorem initial_degree (P : ℝ[X]) (d : ℕ) : (initial P d).natDegree ≤ d :=
  natDegree_sum_le_of_forall_le _ _ fun _ hj =>
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ (mem_range.mp hj))

theorem geo (n : ℕ) : (∑ i ∈ range n, (1/2:ℝ)^i) ≤ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ',pow_zero]
    simp only [pow_succ',← mul_sum]
    linarith

theorem remainder (hm : 0 ≤ M) (hc : ∀ j, |P.coeff j| ≤ M)
    (ha : a ∈ Set.Icc (0:ℝ) (1/2)) :
    |P.eval a - (initial P d).eval a| ≤ M / 2^d := by
  have hh := eval_eq_sum_range' (p := P)
    (show P.natDegree < (d+1)+P.natDegree from Nat.lt_add_of_pos_left (Nat.succ_pos _)) a
  rw [sum_range_add] at hh
  have he : (initial P d).eval a = ∑ i ∈ range (d+1), P.coeff i * a^i := by
    simp [initial,eval_finsetSum]
  rw [hh,he,add_sub_cancel_left]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i ∈ range P.natDegree, M * (1/2:ℝ)^(d+1) * (1/2:ℝ)^i := by
      refine sum_le_sum fun i _ => ?_
      rw [abs_mul,abs_pow,abs_of_nonneg ha.1,mul_assoc,← pow_add]
      exact mul_le_mul (hc _) (pow_le_pow_left₀ ha.1 ha.2 _) (pow_nonneg ha.1 _) hm
    _ ≤ M * (1/2:ℝ)^(d+1) * 2 := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (geo _) (by positivity)
    _ = M / 2^d := by rw [pow_succ,div_pow,one_pow];ring

theorem initial_bound (hm : 0 ≤ M) (hc : ∀ j, |P.coeff j| ≤ M)
    (hp : ∀ a ∈ Set.Icc (0:ℝ) (1/2), |P.eval a| ≤ 1)
    (a : ℝ) (ha : a ∈ Set.Icc (0:ℝ) (1/2)) :
    |(initial P d).eval a| ≤ 1 + M / 2^d := by
  have he := remainder (d := d) hm hc ha
  have h := abs_sub_abs_le_abs_sub ((initial P d).eval a) (P.eval a)
  rw [abs_sub_comm ((initial P d).eval a)] at h
  linarith [hp _ ha]

end LogRank.Saddle
