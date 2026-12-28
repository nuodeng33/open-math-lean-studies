module

public import LogRank.GradeBudgetBase

/-! The terminal length, retention count and logarithmic dimension fit
in the same base after all iterations. -/

@[expose] public section
set_option autoImplicit false
namespace LogRank.Grade

variable {k b v : ℕ}
set_option exponentiation.threshold 70000

theorem budget_quadratic (k : ℕ) : 2*k*k ≤ (2*k+2)^2 := by
  rw [sq]
  exact Nat.mul_le_mul (by omega) (by omega)

theorem budget_count (hk : 1 ≤ k) (hv : (2*k+2)^65536 ≤ v) (hb : b = v^k) :
    2*k*k ≤ b :=
  (budget_quadratic k).trans (budget_pow hv hb le_rfl (by omega))

theorem budget_length (hk : 1 ≤ k) (hv : (2*k+2)^65536 ≤ v) (hb : b = v^k) :
    (4^k*k)+(4^k*k)+1 ≤ b := by
  let A := 2*k+2
  have hA : 4 ≤ A := by unfold A; omega
  have hh : 4^k*k ≤ A^(k+1) := by
    rw [pow_succ]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hA k) (by unfold A; omega)
  have h₁ : 1 ≤ A^(k+1) := Nat.one_le_pow _ _ (by omega)
  apply le_trans _ (budget_pow hv hb le_rfl (by omega : k+2 ≤ 65536*k))
  change _ ≤ A^(k+2)
  rw [pow_succ' A (k+1)]
  exact (by omega : 4^k*k+4^k*k+1 ≤ 4*A^(k+1)).trans (Nat.mul_le_mul_right _ hA)

private theorem grade_increment (hk : 1 ≤ k) : 2*k+1028+6 ≤ (2*k+2)^7 := by
  have hh : 4096 ≤ (2*k+2)^6 := Nat.pow_le_pow_left (by omega : 4 ≤ 2*k+2) 6
  rw [pow_succ]
  exact (by omega : 2*k+1028+6 ≤ 4096*(2*k+2)).trans (Nat.mul_le_mul_right _ hh)

private theorem grade_coefficient (hk : 1 ≤ k) :
    k+1+(2*k+1028+6)*(2*k*k) ≤ (2*k+2)^10 := by
  let A := 2*k+2
  have hA : 4 ≤ A := by unfold A; omega
  have h₁ : k+1 ≤ A^9 :=
    (show k+1 ≤ A by unfold A; omega).trans (Nat.le_self_pow (by decide) _)
  have h₂ : (2*k+1028+6)*(2*k*k) ≤ A^9 := by
    rw [show 9 = 7+2 by decide,pow_add]
    exact Nat.mul_le_mul (grade_increment hk) (budget_quadratic k)
  change _ ≤ A^10
  rw [show 10 = 9+1 by decide,pow_succ']
  exact (by omega : k+1+(2*k+1028+6)*(2*k*k) ≤ 2*A^9).trans
    (Nat.mul_le_mul_right _ (by omega))

private theorem grade_length (hk : 1 ≤ k) : (8*k)^k*k ≤ (2*k+2)^(3*k+1) := by
  have h₁ : 8 ≤ (2*k+2)^2 :=
    (by decide : 8 ≤ 4^2).trans (Nat.pow_le_pow_left (by omega) _)
  have h₂ : 8*k ≤ (2*k+2)^3 := by
    rw [pow_succ]
    exact Nat.mul_le_mul h₁ (by omega)
  rw [pow_succ,pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left h₂ _) (by omega)

theorem budget_grade (hk : 1 ≤ k) (hv : (2*k+2)^65536 ≤ v) (hb : b = v^k) :
    (k+1+(2*k+1028+6)*(2*k*k)) * ((8*k)^k*k) ≤ b := by
  apply (Nat.mul_le_mul (grade_coefficient hk) (grade_length hk)).trans
  rw [← pow_add]
  exact budget_pow hv hb le_rfl (by omega)

end LogRank.Grade
