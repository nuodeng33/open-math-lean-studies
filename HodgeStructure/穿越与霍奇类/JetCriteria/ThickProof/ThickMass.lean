import ThickLower

/-! A discrete alternative to the integral estimate. No asymptotic step. -/
namespace ThickMass
open Finset

theorem compare {a k J H e d : ℕ}
    (near : ∀ i, i < J → 4*(k+1)*i ≤ a)
    (low : (∑ i ∈ range J, (a-i+(k+1)).choose (k+1)) ≤ H)
    (high : H ≤ e * ∑ i ∈ range (a/d+1), (a-i*d+k).choose k) :
    3 * (a+(k+1)) * (J*d) ≤ 4 * (a+(k+1)+(k+1)*d) * e := by
  have h₁ := ThickLower.total near low
  have h₂ := ThickUpper.cost high
  apply Nat.le_of_mul_le_mul_right _
    (Nat.choose_pos (show k+1 ≤ a+(k+1) by omega))
  calc
    _ = (a+(k+1))*d*(3*J*(a+(k+1)).choose (k+1)) := by ring
    _ ≤ (a+(k+1))*d*(4*H) := Nat.mul_le_mul_left _ h₁
    _ = 4*((a+(k+1))*d*H) := by ring
    _ ≤ 4*((a+(k+1)+(k+1)*d)*e*(a+(k+1)).choose (k+1)) := Nat.mul_le_mul_left _ h₂
    _ = _ := by ring

theorem cap {a k J H e d C : ℕ}
    (near : ∀ i, i < J → 4*(k+1)*i ≤ a)
    (low : (∑ i ∈ range J, (a-i+(k+1)).choose (k+1)) ≤ H)
    (high : H ≤ e * ∑ i ∈ range (a/d+1), (a-i*d+k).choose k)
    (coarse : 4*(a+(k+1)+(k+1)*d) ≤ 3*(a+(k+1))*C) :
    J*d ≤ C*e := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 3*(a+(k+1)) by omega)
  rw [← Nat.mul_assoc _ C e]
  exact (compare near low high).trans (Nat.mul_le_mul_right _ coarse)

theorem mass {a k S H e d C : ℕ}
    (low : ∀ J, J ≤ S → J ≤ a+1 →
        (∑ i ∈ range J, (a-i+(k+1)).choose (k+1)) ≤ H)
    (high : H ≤ e * ∑ i ∈ range (a/d+1), (a-i*d+k).choose k)
    (coarse : 4*(a+(k+1)+(k+1)*d) ≤ 3*(a+(k+1))*C)
    (small : 4*(k+1)*(C*e) < a*d) (he : 0 < e) :
    S*d ≤ C*e ∧ (4*((k+1)*d) ≤ a+(k+1) → S*d < 2*e) := by
  let J := min S (a/(4*(k+1))+1)
  have h₁ : J ≤ S := min_le_left _ _
  have h₂ : J ≤ a/(4*(k+1))+1 := min_le_right _ _
  have hj : J ≤ a+1 := h₂.trans (Nat.add_le_add_right (Nat.div_le_self _ _) _)
  have near (i : ℕ) (hi : i < J) : 4*(k+1)*i ≤ a := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le (by omega)).mp (by omega)
  have bound := cap near (low J h₁ hj) high coarse
  have h₃ : 4*(k+1)*J < a := by
    apply Nat.lt_of_mul_lt_mul_right (a := d)
    rw [Nat.mul_assoc]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ bound) small
  have h₄ : J ≤ a/(4*(k+1)) := by
    rw [Nat.le_div_iff_mul_le (by omega),mul_comm]
    exact h₃.le
  have jS : J = S := by unfold J at *; omega
  rw [←jS]
  refine ⟨bound,fun big => ?_⟩
  have main := compare near (low J h₁ hj) high
  apply Nat.lt_of_mul_lt_mul_left (a := 3*(a+(k+1)))
  calc
    _ ≤ _ := main
    _ < (3*(a+(k+1))*2)*e := Nat.mul_lt_mul_of_pos_right (by omega) he
    _ = _ := by ring

end ThickMass
