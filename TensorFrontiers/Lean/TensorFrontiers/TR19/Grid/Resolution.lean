module

public import TensorFrontiers.TR19.Grid.Finite
public import TensorFrontiers.TR19.Grid.Perturbation

/-!
# A box size for a rational separation bound

Given a positive rational lower bound on the distance between distinct
candidate values, choose an integer resolution making twice the grid error
strictly smaller. Both endpoints of the resulting interval are rational.
-/

@[expose] public section

set_option autoImplicit false

namespace TensorFrontiers.TR19.Grid

variable {d : ℕ} (n : Fin d → ℕ)

/-- One more than the floor avoids a tie at an integral quotient. -/
def resolution (δ : ℚ) : ℕ := ⌊2 * (gridConstant n : ℚ) / δ⌋₊ + 1

def leftEndpoint (K : ℕ) : ℚ := gK n K - (gridConstant n : ℚ) / K

def rightEndpoint (K : ℕ) : ℚ := gK n K + (gridConstant n : ℚ) / K

theorem resolution_pos (δ : ℚ) : 1 ≤ resolution n δ := Nat.succ_pos _

theorem margin (δ : ℚ) (hδ : 0 < δ) :
    2 * ((gridConstant n : ℝ) / resolution n δ) < δ := by
  have hr : (0 : ℚ) < resolution n δ := by
    exact_mod_cast (show 0 < resolution n δ from resolution_pos n δ)
  have hlt : 2 * (gridConstant n : ℚ) / δ < resolution n δ := by
    rw [resolution, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have h : 2 * ((gridConstant n : ℚ) / resolution n δ) < δ := by
    rw [← mul_div_assoc, div_lt_iff₀ hr, mul_comm δ]
    exact (div_lt_iff₀ hδ).mp hlt
  have hreal := (Rat.cast_lt (K := ℝ)).mpr h
  push_cast at hreal
  exact hreal

theorem mem_interval (K : ℕ) (r : ℝ) :
    r ∈ Set.Icc (leftEndpoint n K : ℝ) (rightEndpoint n K : ℝ) ↔
      |(gK n K : ℝ) - r| ≤ (gridConstant n : ℝ) / K := by
  unfold leftEndpoint rightEndpoint
  push_cast
  rw [Set.mem_Icc, abs_sub_le_iff]
  constructor <;> rintro ⟨hl,hu⟩ <;> constructor <;> linarith

end TensorFrontiers.TR19.Grid
