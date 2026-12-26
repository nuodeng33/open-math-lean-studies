module
public import RollingFourier.FrequencyCosts
@[expose] public section
namespace MultiplicationBudget.RollingFourier
noncomputable section

theorem second_term_fourier_bound (t v s R T lam a : ℝ)
    (_ht : 512 ≤ t) (hv : v ≤ t/4) (hs : 128 ≤ s) (hst : s ≤ t/8)
    (hR0 : 0 ≤ R) (hRt : R ≤ t) (hlam : lam ≤ (R+1)/8)
    (_ha : 0 ≤ a) (ha' : a ≤ (2:ℝ)^(v+1-t))
    (hT : t+v+4*s+R/2 ≤ T ∨ T=2*t) :
    (2:ℝ)^lam * ((2:ℝ)^62*a*(2:ℝ)^(-T)+(2:ℝ)^(-8*t)) ≤
      (2:ℝ)^(-2*t-3*s) := by
  have hbase : (0:ℝ) < 2 := by norm_num
  have hmainExp : lam+62+(v+1-t)-T ≤ -2*t-3*s-1 := by
    rcases hT with h | h <;> linarith
  have herrExp : lam-8*t ≤ -2*t-3*s-1 := by linarith
  have hmain : (2:ℝ)^lam*((2:ℝ)^62*a*(2:ℝ)^(-T)) ≤ (2:ℝ)^(-2*t-3*s-1) := by
    calc
      _ ≤ (2:ℝ)^lam*((2:ℝ)^62*(2:ℝ)^(v+1-t)*(2:ℝ)^(-T)) := by gcongr
      _ = (2:ℝ)^(lam+62+(v+1-t)-T) := by
        rw [show (2:ℝ)^62=(2:ℝ)^(62:ℝ) by norm_num]
        rw [← Real.rpow_add hbase,← Real.rpow_add hbase,← Real.rpow_add hbase]
        congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hmainExp
  have herr : (2:ℝ)^lam*(2:ℝ)^(-8*t) ≤ (2:ℝ)^(-2*t-3*s-1) := by
    rw [← Real.rpow_add hbase]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  rw [mul_add]
  calc
    _ ≤ (2:ℝ)^(-2*t-3*s-1)+(2:ℝ)^(-2*t-3*s-1) := add_le_add hmain herr
    _ = _ := by
      rw [show -2*t-3*s = (-2*t-3*s-1)+1 by ring, Real.rpow_add hbase, Real.rpow_one]
      ring
end
end MultiplicationBudget.RollingFourier
