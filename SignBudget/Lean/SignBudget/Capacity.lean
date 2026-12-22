module

public import SignBudget.EndpointLaw
public import SignBudget.Jets
public import SignBudget.FourUpper

@[expose] public section

set_option autoImplicit false
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section
namespace SignBudget.Endpoint

open Jets

theorem half_degree {m r : ℕ} (hm : 2^m ≤ 2*r) :
    ∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 < δ → δ < 1 → c*(1-δ)^r ≤ E m δ := by
  by_contra! hn
  let b (n : ℕ) : ℝ := 1/(n+1:ℝ)
  have hs (n : ℕ) : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ ε, ∃ p : Poly,
      Feasible m p ∧ Fits p δ ε ∧ ε ≤ b n*(1-δ)^r := by
    obtain ⟨δ,hδ,h1,h⟩ := hn (b n) (by unfold b; positivity)
    obtain ⟨ε,⟨p,hp,he⟩,hl⟩ := exists_lt_of_csInf_lt (errors_nonempty m δ) h
    exact ⟨δ,hδ,h1,ε,p,hp,he,hl.le⟩
  choose δ hδ h1 ε p hp he hl using hs
  have hp' (n : ℕ) : (p n).natDegree ≤ 2*r := (hp n).bound.trans hm
  have hr : 0 < 2*r := lt_of_lt_of_le (by positivity) hm
  have hj := moving_ends hm p δ ε b hδ h1 hp he hl tendsto_one_div_add_atTop_nhds_zero_nat
  have hjet (w : Bool) (j : ℕ) (hjr : j < r) :
      Tendsto (fun n => (taylor (point w) (derivative (p n))).coeff j) atTop (𝓝 0) := by
    have hh := (hj w (j+1) hjr).mul_const ((j:ℝ)+1)
    simpa [taylor_derivative,coeff_derivative,map_sub,coeff_sub,taylor_C,coeff_C] using hh
  have hh := two_points (N := 2*r-1) (r := r) (by omega)
    (fun n => derivative (p n))
    (fun n => (natDegree_derivative_le _).trans (Nat.sub_le_sub_right (hp' n) 1))
    hjet
  have hpos (j : ℕ) (h : j ≠ 0) : Tendsto (fun n => (p n).coeff j) atTop (𝓝 0) := by
    cases j with
    | zero => contradiction
    | succ j =>
      simpa only [coeff_derivative,mul_div_cancel_right₀ _ (by positivity : (j:ℝ)+1 ≠ 0),
        zero_div] using (hh j).div_const ((j:ℝ)+1)
  have hsub : Tendsto (fun n => (p n).eval 1 - (p n).eval (-1)) atTop (𝓝 0) := by
    have eq (n : ℕ) (x : ℝ) : (p n).eval x =
        ∑ j ∈ Finset.range (2*r+1), (p n).coeff j * x^j := by
      apply Eq.trans (congrArg (Polynomial.eval x) ((p n).as_sum_range' (2*r+1) (by
        exact Nat.lt_succ_of_le (hp' n))))
      simp only [Polynomial.eval_finsetSum,eval_monomial]
    simp only [eq,←Finset.sum_sub_distrib,←mul_sub]
    rw [show (0:ℝ) = ∑ _j ∈ Finset.range (2*r+1), (0:ℝ) by simp]
    apply tendsto_finsetSum
    intro j _
    by_cases h : j = 0
    · simp [h]
    simpa only [zero_mul] using (hpos j h).mul_const ((1:ℝ)^j - (-1)^j)
  have hdiff := (hj true 0 (by omega)).sub (hj false 0 (by omega))
  have hc := hdiff.add_const 2
  have hh : Tendsto (fun n => (p n).eval 1 - (p n).eval (-1)) atTop (𝓝 2) := by
    simp only [taylor_coeff_zero,point, ite_true, Bool.false_eq_true, ite_false,
      eval_sub, eval_C, sub_zero,zero_add] at hc
    apply hc.congr'
    filter_upwards with n
    ring
  exact (by norm_num : (0:ℝ) ≠ 2) (tendsto_nhds_unique hsub hh)

theorem order_le {m n : ℕ} {c : ℝ} (hc : 0 < c)
    (he : ∀ δ, 0 < δ → δ < 1 → c*(1-δ)^n ≤ E m δ) :
    order m ≤ n := by
  have h := (tendsto_id (x := atTop (α := ℝ))).const_div_atTop (Real.log c)
  have hl : Tendsto (fun t => (n:ℝ) - Real.log c / t) atTop (𝓝 (n:ℝ)) := by
    simpa using (tendsto_const_nhds (x := (n:ℝ))).sub h
  apply le_of_tendsto_of_tendsto (order_limit m) hl
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  obtain ⟨ha,hb⟩ := interval ht
  have hu := he _ ha hb
  rw [sub_sub_cancel] at hu
  have hh := Real.log_le_log (by positivity) hu
  rw [Real.log_mul hc.ne' (by positivity),Real.log_pow,Real.log_exp] at hh
  unfold err
  field_simp
  linarith

theorem le_order {m n : ℕ} {c : ℝ} (hc : 0 < c)
    (he : ∀ δ, 0 < δ → δ < 1 → E m δ ≤ c*(1-δ)^n) :
    (n:ℝ) ≤ order m := by
  have h := (tendsto_id (x := atTop (α := ℝ))).const_div_atTop (Real.log c)
  have hl : Tendsto (fun t => (n:ℝ) - Real.log c / t) atTop (𝓝 (n:ℝ)) := by
    simpa using (tendsto_const_nhds (x := (n:ℝ))).sub h
  apply le_of_tendsto_of_tendsto hl (order_limit m)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  obtain ⟨ha,hb⟩ := interval ht
  have hu := he _ ha hb
  rw [sub_sub_cancel] at hu
  have hh := Real.log_le_log (positive_error _ ha hb) hu
  rw [Real.log_mul hc.ne' (by positivity),Real.log_pow,Real.log_exp] at hh
  unfold err
  field_simp
  linarith

theorem order_succ (m : ℕ) : order (m+1) ≤ (2:ℝ)^m := by
  obtain ⟨c,hc,he⟩ := half_degree (show 2^(m+1) ≤ (2:ℕ)*2^m by rw [pow_succ'])
  simpa using order_le hc he

theorem order_four : order 4 = 7 := by
  obtain ⟨c,hc,he⟩ := Four.matching
  have h := order_le hc (fun δ hδ h1 => (he δ hδ h1).1)
  have h' := le_order (by norm_num : (0:ℝ)<64) (fun δ hδ h1 => (he δ hδ h1).2)
  norm_num at h h'
  exact le_antisymm h h'

end SignBudget.Endpoint
