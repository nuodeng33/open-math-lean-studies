module

public import LogRank.AurigaCert
public import LogRank.ThermoRun

/-! Insert pointwise clock weights into the hypotheses of the thermal inequalities. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Auriga

open Real Finset Matrix Jet Compression Square Square.Fast Square.Fast.Brook
open scoped Classical
variable {I J L H D Z : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype H]
    [Fintype D] [Fintype Z]
    {d h n N : ℕ} {a t κ τ U V W : ℝ}

theorem split (t : ℝ) (i : ℕ) : weight t i ≤ rate t i := by
  rw [weight,sq]
  exact mul_le_of_le_one_left (rate_pos _ _).le (rate_le_one _ _)

theorem speed {s : ℝ} (hs : |s| ≤ 2) (i : ℕ) (t : ℝ) :
    (s*b i t)^2 ≤ 8 * weight t i * g i t := by
  have he : s^2 ≤ 4 := by
    simpa [show (2:ℝ)^2 = 4 by norm_num] using pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [mul_pow]
  exact (mul_le_mul he (Thermo.b_sq_rate i t) (sq_nonneg _) (by norm_num)).trans_eq
    (by rw [weight,rate]; ring)

omit [Fintype I] in
theorem valid (p : I → ℕ) (s : I → ℝ) :
    Thermo.Valid (fun i => Brook.V (p i) (s i)) := by
  intro i
  exact ⟨le_trans (by norm_num) (V_lower _ _),(V_le_one _ _).trans (by norm_num)⟩

omit [Fintype I] in
theorem valid_mul (p : I → ℕ) (s e : I → ℝ) (he : ∀ i, 1/2 ≤ e i ∧ e i ≤ 2) :
    Thermo.Valid (fun i => e i * Brook.V (p i) (s i)) := by
  intro i
  have hh := he i
  have hp : 0 ≤ e i := le_trans (by norm_num) hh.1
  constructor
  · rw [show (1:ℝ)/4 = 1/2*(1/2) by norm_num]
    exact mul_le_mul hh.1 (V_lower _ _) (by norm_num) hp
  exact (mul_le_of_le_one_right hp (V_le_one _ _)).trans hh.2

variable {M : Matrix I (I × I) ℝ} {w : I → ℝ}
    {r ε : ℝ} {m : ℕ}

theorem run (p : I → ℕ) (s : I → ℝ)
    (hc : Thermo.Cert M w (fun i => rate (s i) (p i)) (fun i => weight (s i) (p i)))
    (hd : 1 ≤ d) (hm : d ≤ 2^m) (hr : 0 < r) (he : 0 < ε) (he' : ε ≤ 1)
    (hs : 2^40 * ((m:ℝ)+2) * √(d:ℝ) ≤ ε * r) :
    Thermo.Run M w (fun i => rate (s i) (p i)) (fun i => weight (s i) (p i))
      (fun i => g (p i) (s i)) d m r ε :=
  ⟨hc,fun _ => weight_pos _ _,fun _ => weight_le_one _ _,
    fun _ => split _ _,fun _ => Thermo.rate_le _ _,hd,hm,hr,he,he',hs⟩

end LogRank.Auriga
