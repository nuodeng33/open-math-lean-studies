import JordanFrameCount

namespace JordanFrame

variable {m l i v r : ℕ}

def rebate (m l : ℕ) := if l∣m then 1 else 0
def falling (m l : ℕ) := (m+1)*(m/l)-rebate m l

theorem rem_bonus (m l : ℕ) : 1 ≤ m%l + rebate m l := by
  unfold rebate
  by_cases h : l∣m
  · rw [ite_eq_left h]; omega
  · have := mt Nat.dvd_of_mod_eq_zero h
    omega

theorem block_length (hl : 2≤l) (hi : i≤m) (hv : i/l ≤ v) (h : v < m/l) :
    2*(m/l-v) ≤ m-i + rebate m l := by
  have e := Nat.mod_add_div m l
  have a := Nat.mod_add_div i l
  have b := Nat.mod_lt i (show 0<l by omega)
  have c := Nat.mul_le_mul_left l hv
  have z := rem_bonus m l
  have h₀ : l*(v+1)+2*(m/l-v-1) ≤ l*(m/l) := by
    have u := Nat.mul_le_mul_right (m/l-v-1) hl
    have e₀ : l*(v+1)+l*(m/l-v-1) = l*(m/l) := by rw [← Nat.mul_add]; congr 1; omega
    omega
  rw [Nat.mul_add,Nat.mul_one] at h₀
  omega

theorem price_bound (hm : 2≤m) (hl : 2≤l) (hi : i≤m) (hv : i/l ≤ v) :
    falling m l ≤ height (m+1) m i v := by
  simp only [height,falling,Nat.add_sub_cancel]
  by_cases h : v < m/l
  · have h₀ := block_length hl hi hv h
    have hr : rebate m l ≤ 1 := by unfold rebate; split <;> omega
    have hr' : m/l ≤ m-i+v := by omega
    have a : 2*(m/l)+0 ≤ m-i + rebate m l +2*v := by omega
    have c : v+rebate m l ≤ m/l := by omega
    apply Nat.sub_le_of_le_add
    nlinarith [Nat.mul_le_mul_left m a, Nat.mul_le_mul_left (m-1) c,
      Nat.mul_le_mul_left m hr', Nat.sub_add_cancel (show 1≤m by omega)]
  · have := Nat.mul_le_mul_left (m+1) (le_of_not_gt h)
    omega

end JordanFrame
