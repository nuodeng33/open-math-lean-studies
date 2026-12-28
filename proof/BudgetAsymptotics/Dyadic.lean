module

public import Connections.SecondTerm

@[expose] public section

namespace MultiplicationBudget.BudgetAsymptotics.Segment
open Filter SecondTerm
open scoped Topology
noncomputable section

/-- Round up to a binary power, relative error strictly smaller than a doubling. -/
theorem dyadic_upper {x : ℝ} (hx : 1 ≤ x) :
    x ≤ (2:ℝ)^⌈Real.logb 2 x⌉₊ ∧ (2:ℝ)^⌈Real.logb 2 x⌉₊ < 2*x := by
  have hp : 0 < x := lt_of_lt_of_le one_pos hx
  have h₂ : (1:ℝ) < 2 := by norm_num
  have ha := Nat.le_ceil (Real.logb 2 x)
  have hb := Nat.ceil_lt_add_one (Real.logb_nonneg h₂ hx)
  have h₁ := (Real.logb_le_iff_le_rpow h₂ hp).mp ha
  have h₃ := Real.rpow_lt_rpow_of_exponent_lt h₂ hb
  rw [Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_logb (by norm_num)
      (by norm_num) hp, Real.rpow_one, Real.rpow_natCast, mul_comm x] at h₃
  rw [Real.rpow_natCast] at h₁
  exact ⟨h₁,h₃⟩

def level (m : ℕ) : ℝ := ⌊T m⌋₊
def rootLevel (m : ℕ) : ℝ := ⌊√(level m)⌋₊
def inflation (m : ℕ) := 1 + 8 / rootLevel m
def base (m : ℕ) : ℝ := (9:ℝ)/8 * m * level m / inflation m
def depth (m : ℕ) := ⌈Real.logb 2 (base m)⌉₊
def phase (m : ℕ) := (m:ℝ)*level m / (2^(depth m + 1) * inflation m)
def tail (m : ℕ) := ⌈Real.logb 2 ((level m)^4)⌉₊
def grid (m : ℕ) : ℝ := 2^(tail m)
def size (m : ℕ) := 2 * grid m ^ 6

theorem phase_identity (m : ℕ) :
    phase m = (4:ℝ)/9 * base m / 2^(depth m) := by
  unfold phase base
  rw [pow_succ]
  ring

theorem phase_range {m : ℕ} (hm : 1 ≤ base m) :
    phase m ∈ Set.Ioc (2/9 : ℝ) (4/9) := by
  obtain ⟨ha,hb⟩ := dyadic_upper hm
  rw [phase_identity]
  exact ⟨(lt_div_iff₀ (by positivity : (0:ℝ) < 2^(depth m))).mpr (by
           unfold depth
           linarith),
         (div_le_iff₀ (by positivity : (0:ℝ) < 2^(depth m))).mpr (by
           unfold depth
           linarith)⟩

theorem depth_identity {m : ℕ} (hm : 0 < m) (hl : 0 < level m) :
    (depth m : ℝ) = T m + Real.logb 2 (level m) - 1 - Real.logb 2 (inflation m)
        - Real.logb 2 (phase m) := by
  have hi : 0 < inflation m := by unfold inflation rootLevel; positivity
  unfold phase
  rw [Real.logb_div (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity) (by positivity),
    Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  unfold T
  push_cast
  ring

theorem grid_bounds {m : ℕ} (hl : 1 ≤ level m) :
    level m ^ 4 ≤ grid m ∧ grid m < 2 * level m ^ 4 :=
  dyadic_upper (one_le_pow₀ hl)

theorem size_bounds {m : ℕ} (hl : 1 ≤ level m) :
    2 * level m ^ 24 ≤ size m ∧ size m ≤ 128 * level m ^ 24 := by
  obtain ⟨h₁,h₂⟩ := grid_bounds hl
  unfold size
  constructor
  · rw [show 24 = 4 * 6 from rfl, pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₁ 6) (by norm_num)
  · calc
      _ ≤ 2 * (2 * level m ^ 4)^6 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold grid; positivity) h₂.le 6) (by norm_num)
      _ = 128 * level m ^ 24 := by ring

end
end MultiplicationBudget.BudgetAsymptotics.Segment
