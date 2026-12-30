module

public import LogRank.PhotonQubitBase

/-! A binary mixture of the two unnormalised signals has a logarithmic entropy gain. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Photon

open Matrix Real StatePick BinaryGrowth

private theorem trace_of_square {I : Type} [Fintype I] {A : Matrix I I ℝ} (R : View A) :
    (A * A).trace = ∑ i, R.d i * R.d i := by
  classical
  conv => lhs; arg 1; rw [R.eq]
  rw [Angle.build_prod R.right,rebuild,trace_mul_comm,← Matrix.mul_assoc,
    R.right,Matrix.one_mul,trace_diagonal]

private theorem pair_product {A : Matrix Bool Bool ℝ} (R : View A) :
    R.d true * R.d false =
      A true true * A false false - A true false * A false true := by
  have ht : R.d true + R.d false = A.trace := by
    simpa only [Fintype.sum_bool] using R.sum_d
  have hs : (A * A).trace = R.d true * R.d true + R.d false * R.d false := by
    rw [trace_of_square R,Fintype.sum_bool]
  calc
    _ = ((R.d true + R.d false)^2 -
        (R.d true * R.d true + R.d false * R.d false))/2 := by ring
    _ = _ := by
      rw [ht,← hs]
      simp only [trace,diag_apply,Matrix.mul_apply,Fintype.sum_bool]
      ring

theorem qubit_val (s : ℝ) (U : View (qubit s)) :
    U.val = (1 + s^2)/2 * log ((1 + s^2)/2) := by
  have hz : U.d true * U.d false = 0 := by
    rw [pair_product]
    simp [qubit]
    ring
  have ht : U.d true + U.d false = (1 + s^2)/2 := by
    simpa only [Fintype.sum_bool,qubit_trace] using U.sum_d
  rw [View.val,Fintype.sum_bool,← ht]
  rcases mul_eq_zero.mp hz with h|h <;> simp [h]

private theorem entropy_pair {a x y : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : x + y ≤ 1) (hd : a * (x * y) ≤ (x + y)^2) :
    x*y*log a ≤ (x+y)*log (x+y) - (x*log x + y*log y) := by
  rcases hx.eq_or_lt with hx|hx
  · simp [← hx]
  rcases hy.eq_or_lt with hy|hy
  · simp [← hy]
  have hp := mul_pos hx hy
  have ht := add_pos hx hy
  have hl : log a ≤ (log (x+y) - log x) + (log (x+y) - log y) := by
    calc
      _ ≤ log ((x+y)^2/(x*y)) := log_le_log ha ((le_div_iff₀ hp).mpr hd)
      _ = _ := by
        rw [log_div (pow_ne_zero _ ht.ne') hp.ne',log_mul hx.ne' hy.ne',log_pow]
        push_cast
        ring
  have h₁ : x*y ≤ x := mul_le_of_le_one_right hx.le ((le_add_of_nonneg_left hx.le).trans hs)
  have h₂ : x*y ≤ y := mul_le_of_le_one_left hy.le ((le_add_of_nonneg_right hy.le).trans hs)
  have l₁ := sub_nonneg.mpr (log_le_log hx (le_add_of_nonneg_right hy.le))
  have l₂ := sub_nonneg.mpr (log_le_log hy (le_add_of_nonneg_left hx.le))
  calc
    _ ≤ x*y * ((log (x+y) - log x) + (log (x+y) - log y)) :=
      mul_le_mul_of_nonneg_left hl hp.le
    _ ≤ x * (log (x+y) - log x) + y * (log (x+y) - log y) := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right h₁ l₁) (mul_le_mul_of_nonneg_right h₂ l₂)
    _ = _ := by ring

private theorem signal_product (p c : ℝ)
    (R : View (p • qubit c + (1 - p) • qubit (-c))) :
    R.d true * R.d false = p*(1-p)*c^2 := by
  rw [pair_product]
  simp [qubit]
  ring

private theorem signal_sum (p c : ℝ)
    (R : View (p • qubit c + (1 - p) • qubit (-c))) :
    R.d true + R.d false = (1+c^2)/2 := by
  have ht := R.sum_d
  rw [Fintype.sum_bool,trace_add,trace_smul,trace_smul,qubit_trace,qubit_trace,
    smul_eq_mul,smul_eq_mul] at ht
  rw [ht]
  ring

/-- No division by the trace is needed. The two endpoint probabilities
are included, and the change in entropy has coefficient one. -/
theorem qubit_gain {a p : ℝ} (ha : 1 ≤ a) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (U : View (qubit (1 / √a))) (T : View (qubit (-(1 / √a))))
    (R : View (p • qubit (1 / √a) + (1 - p) • qubit (-(1 / √a)))) :
    p*(1-p)/a * log a ≤ p*U.val + (1-p)*T.val - R.val := by
  have ha₀ : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hc : (1 / √a)^2 = 1/a := by rw [div_pow,one_pow,sq_sqrt ha₀.le]
  have ht := signal_sum p (1 / √a) R
  have hd : R.d true * R.d false = p*(1-p)/a := by
    rw [signal_product,hc,mul_one_div]
  have hs : R.d true + R.d false ≤ 1 := by
    rw [ht,hc]
    have hh : 1/a ≤ 1 := (div_le_iff₀ ha₀).mpr (by simpa only [one_mul])
    linarith only [hh]
  have hk : a * (R.d true * R.d false) ≤ (R.d true + R.d false)^2 := by
    rw [hd,mul_div_cancel₀ _ ha₀.ne']
    have h₁ : p*(1-p) ≤ 1/4 := by
      have h₀ := mul_nonneg hp (sub_nonneg.mpr hp')
      nlinarith only [h₀,sq_nonneg (p - 1/2)]
    have h₂ : 1/2 ≤ R.d true + R.d false := by
      rw [ht]
      linarith only [sq_nonneg (1 / √a)]
    exact h₁.trans (by nlinarith only [h₂])
  have hh := entropy_pair ha₀ (R.nn true) (R.nn false) hs hk
  rw [hd,ht] at hh
  rw [qubit_val,qubit_val,neg_sq,View.val,Fintype.sum_bool]
  linarith only [hh]

end LogRank.Photon
