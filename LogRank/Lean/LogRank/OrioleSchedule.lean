module

public import LogRank.OrioleScheduleRamp

/-! One full staircase followed by the final precision-one block. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Oriole

variable {z n p : ℕ}

theorem Run.schedule (hz : 8 ≤ z) (hn : n = z^2) (hp : 1 ≤ p) :
    Run z n p 0 (duration n p) (first z n p) 10 := by
  have hc := square_room hz hn
  have ht : Allowed n p 1 (32*n*p) := by
    unfold Allowed
    rw [mul_one]
    exact Nat.le_add_right _ _
  have h₀ := block (h := 4*n) (Rate.tail (by omega : 8 ≤ n)) hc ht le_rfl
    (by decide) (stop _ 10)
  rw [Nat.add_zero,show 10+4*n*4 = 10+16*n by ring] at h₀
  exact plateau (by omega : n-z-1+1+z = n) hp (by omega) h₀

theorem capacity_area (hz : 8 ≤ z) (hn : n = z^2) :
    (n-2)^2 ≤ (n+z)*(n-z-1) := by
  have hc := square_room hz hn
  have ha : n-2+2 = n := by omega
  have hb : n-z-1+(z+1) = n := by omega
  have he : (n-2)^2 + 2*n = (n+z)*(n-z-1) + z+4 := by
    linarith only [ha,congrArg (fun u => u^2) ha,congrArg (fun u => (n+z)*u) hb,hn]
  omega

theorem initial_exponent (hz : 8 ≤ z) (hn : n = z^2) (p : ℕ) :
    capacity n*p+1 ≤ first z n p*2 := by
  unfold capacity first
  linarith only [Nat.mul_le_mul_left (256*p) (capacity_area hz hn),Nat.zero_le n]

end LogRank.Oriole
