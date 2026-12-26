module

public import AResultant.Pencil

/-! A-QUADRIC-INFINITY §2. Degree table after Laurent substitution. -/
@[expose] public section
namespace MultiplicationBudget.AResultant
open Polynomial Matrix
noncomputable section

namespace Pencil

variable {R : Type*} [CommRing R] (d : Pencil R)

theorem a_degree (h : d.Bounds) : d.a.natDegree ≤ 3 := by
  unfold a
  apply (natDegree_add_le _ _).trans
  apply max_le h.a₁
  exact (natDegree_mul_le.trans (by rw [natDegree_C,h.c];decide))

theorem h_degree (h : d.Bounds) : d.h.natDegree ≤ 4 := by
  unfold Pencil.h
  apply (natDegree_add_le _ _).trans
  apply max_le h.a₀
  apply natDegree_mul_le.trans
  exact Nat.add_le_add h.J h.c.le

theorem f_degree (h : d.Bounds) :
    ∀ k ≤ 6, (d.f.coeff k).natDegree ≤ dx k := by
  intro k hk
  rw [coeff_f _ _ hk]
  interval_cases k
  · change (-C d.κ * d.c^3).natDegree ≤ 6
    apply natDegree_mul_le.trans
    rw [natDegree_neg,natDegree_C,zero_add]
    exact natDegree_pow_le.trans (by rw [h.c])
  · exact (natDegree_zero (R := R)).le.trans (Nat.zero_le _)
  · change (-d.c * d.b).natDegree ≤ 5
    apply natDegree_mul_le.trans
    rw [natDegree_neg,h.c]
    exact Nat.add_le_add_left h.b 2
  · exact (natDegree_zero (R := R)).le.trans (Nat.zero_le _)
  · exact d.a_degree h
  · change (2*d.a₂).natDegree ≤ 1
    rw [two_mul]
    exact (natDegree_add_le _ _).trans (max_le h.a₂ h.a₂)
  · exact (natDegree_C _).le

theorem g_degree (h : d.Bounds) :
    ∀ k ≤ 5, (d.g.coeff k).natDegree ≤ dy k := by
  intro k hk
  rw [coeff_g _ _ hk]
  interval_cases k
  · change (C d.κ * d.c^2 * d.c.derivative).natDegree ≤ 5
    apply natDegree_mul_le.trans
    refine Nat.add_le_add (?_ : _ ≤ 4) (?_ : _ ≤ 1)
    · apply natDegree_mul_le.trans
      rw [natDegree_C,zero_add]
      exact natDegree_pow_le.trans (by rw [h.c])
    exact (natDegree_derivative_le d.c).trans (by rw [h.c])
  · exact (natDegree_zero (R := R)).le.trans (Nat.zero_le _)
  · change (d.c*d.b).derivative.natDegree ≤ 4
    apply (natDegree_derivative_le _).trans
    exact Nat.sub_le_sub_right (Nat.le_trans natDegree_mul_le (Nat.add_le_add h.c.le h.b)) 1
  · exact (natDegree_derivative_le d.h).trans (Nat.sub_le_sub_right (d.h_degree h) 1)
  · exact (natDegree_derivative_le d.a).trans (Nat.sub_le_sub_right (d.a_degree h) 1)
  · exact (natDegree_derivative_le d.a₂).trans (Nat.sub_le_sub_right h.a₂ 1)

theorem res_degree (h : d.Bounds) : d.res.natDegree ≤ 38 :=
  degree38 _ _ (d.f_degree h) (d.g_degree h)

end Pencil

end
end MultiplicationBudget.AResultant
