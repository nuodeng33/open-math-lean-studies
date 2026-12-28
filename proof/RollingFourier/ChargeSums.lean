module
public import RollingFourier.FourierTail

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open Finset
noncomputable section

/-- An absolute bound for the factor j² 2^(-j/2), uniformly in the
number of levels. The ratio is 1/sqrt(2), so its series is summable. -/
theorem rejection_coefficient_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ, (j:ℝ)^2*(1/Real.sqrt 2)^j ≤ C := by
  let r : ℝ := 1/Real.sqrt 2
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    have h : (1:ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    exact (div_lt_one (by positivity)).2 h
  have hs : Summable (fun j : ℕ => (j:ℝ)^2*r^j) :=
    summable_pow_mul_geometric_of_norm_lt_one 2 (by rwa [Real.norm_eq_abs,abs_of_nonneg hr0])
  refine ⟨∑' j : ℕ, (j:ℝ)^2*r^j,tsum_nonneg fun _ => by positivity,fun j => ?_⟩
  exact hs.le_tsum j (fun _ _ => by positivity)

/-- Summing over the actual preparation/level index type, the rejection
coefficient is uniformly controlled by the smallest logarithmic scale;
all ordinary-window costs may be charged directly, not the number of
sampling gates. -/
theorem uniform_level_cost {ι : Type} (S : Finset ι) (j : ι → ℕ)
    (u R : ι → ℝ) (u₀ : ℝ) (hu : 0 < u₀)
    (huge : ∀ i ∈ S, u₀ ≤ u i) (hR : ∀ i ∈ S, 0 ≤ R i) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∑ i ∈ S, (j i:ℝ)^2*(1/Real.sqrt 2)^(j i)/ (u i)^3 * R i) ≤
        C/u₀^3 * (∑ i ∈ S, R i) := by
  obtain ⟨C,hC,hb⟩ := rejection_coefficient_bound
  refine ⟨C,hC,?_⟩
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  have hu' : 0 < u i := hu.trans_le (huge i hi)
  apply mul_le_mul_of_nonneg_right _ (hR i hi)
  calc
    _ ≤ C/(u i)^3 := div_le_div_of_nonneg_right (hb _) (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left hC (by positivity) (pow_le_pow_left₀ hu.le (huge i hi) _)

/-- Geometric charge estimate, with an actual finite sequence of
scales and no asymptotic charge assumption. -/
theorem geometric_charge (a : ℕ → ℝ) (m : ℕ) (r : ℝ)
    (ha : 0 ≤ a 0) (hr : 0 ≤ r) (hr' : r < 1)
    (hstep : ∀ i, a (i+1) ≤ r*a i) :
    (∑ i ∈ range m, a i) ≤ a 0/(1-r) := by
  have hterm : ∀ i, a i ≤ a 0*r^i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      calc
        _ ≤ r*a i := hstep i
        _ ≤ r*(a 0*r^i) := mul_le_mul_of_nonneg_left ih hr
        _ = _ := by rw [pow_succ]; ring
  calc
    _ ≤ ∑ i ∈ range m, a 0*r^i := sum_le_sum fun i _ => hterm i
    _ = a 0 * ∑ i ∈ range m, r^i := by rw [mul_sum]
    _ ≤ a 0 * (1/(1-r)) := by
      have hs := summable_geometric_of_norm_lt_one (by rwa [Real.norm_eq_abs,abs_of_nonneg hr])
      apply mul_le_mul_of_nonneg_left _ ha
      rw [one_div,← tsum_geometric_of_norm_lt_one (by rwa [Real.norm_eq_abs,abs_of_nonneg hr])]
      exact hs.sum_le_tsum _ (fun _ _ => pow_nonneg hr _)
    _ = _ := by ring

/-- The deficient-window scale estimate uses p=1/20; for scales decreasing
by a factor at least 3/2, powers of scale form a geometric sequence.
This is the precise bounded charge sum from the first deficient scale. -/
theorem deficient_scale_charge (L : ℕ → ℝ) (m : ℕ)
    (p : ℝ) (hp : 0 < p) (hL : ∀ i, 0 ≤ L i)
    (hstep : ∀ i, L (i+1) ≤ (2/3:ℝ)*L i) :
    (∑ i ∈ range m, (L i)^p) ≤ (L 0)^p / (1-(2/3:ℝ)^p) := by
  apply geometric_charge (fun i => (L i)^p) m ((2/3:ℝ)^p)
    (Real.rpow_nonneg (hL _) _) (by positivity)
    (Real.rpow_lt_one (by norm_num) (by norm_num) hp)
  intro i
  calc
    _ ≤ ((2/3:ℝ)*L i)^p := Real.rpow_le_rpow (hL _) (hstep _) hp.le
    _ = _ := Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2/3) (hL i)

end
end MultiplicationBudget.RollingFourier
