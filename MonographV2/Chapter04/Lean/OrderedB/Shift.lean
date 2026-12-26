module

public import OrderedB.Gates

/-! The same two raw slots act by translation both before and after monic division. -/
@[expose] public section
namespace MultiplicationBudget.OrderedB
open Filter Topology Polynomial
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 2000000

variable {R : Type*} [CommRing R] [Nontrivial R]

omit [Nontrivial R] in
theorem pair_change {p : R[X]} {n : ℕ} (h : Centered p n) (hp : 0 < n) (s r : R) :
    (p * lin2 r s).coeff (n+2) = s ∧ (p * lin2 r s).coeff (n+1) = r ∧
      (p * lin2 r s).natDegree ≤ n+2 := by
  have hd := (natDegree_mul_le (p := p) (q := lin2 r s)).trans
    (Nat.add_le_add h.degree.le (bound2 r s))
  refine ⟨?_,?_,hd⟩
  · rw [lin2,mul_add,mul_left_comm p (C r),mul_left_comm p (C s),coeff_add,
      coeff_C_mul,coeff_C_mul,coeff_mul_X,coeff_mul_X_pow,h.top,
      coeff_eq_zero_of_natDegree_lt (show p.natDegree < n+1 by rw [h.degree]; omega)]
    ring
  · rw [lin2,mul_add,mul_left_comm p (C r),mul_left_comm p (C s),coeff_add,
      coeff_C_mul,coeff_C_mul,coeff_mul_X,coeff_mul_X_pow',h.top,
      ite_eq_left (show 2 ≤ n+1 by omega),show n+1-2 = n-1 by omega,h.prev hp]
    ring

variable (z : Rest R) (u v s r : R)

theorem raw_change :
    (Y z (u+s) (v+r)).coeff 22 = (Y z u v).coeff 22 + s ∧
    (Y z (u+s) (v+r)).coeff 21 = (Y z u v).coeff 21 + r ∧
    ∀ k, 22 < k → (Y z (u+s) (v+r)).coeff k = (Y z u v).coeff k := by
  have ⟨h₁,h₂,h₃⟩ := pair_change ((D_top z).mul (J_top z)) (by decide) s r
  rw [shift,delta,← mul_assoc]
  refine ⟨by rw [coeff_add,h₁],by rw [coeff_add,h₂],fun k hk => ?_⟩
  rw [coeff_add,coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h₃ hk),add_zero]

def V := Y z u v /ₘ D z /ₘ D z
def P := (Y z u v /ₘ D z) %ₘ D z
def W := D z /ₘ V z u v
def L := D z %ₘ V z u v

theorem V_monic : (V z u v).Monic := by
  have h := D_top z
  have h' := Y_top z u v
  have hq : (Y z u v /ₘ D z).natDegree = 20 := by
    rw [natDegree_divByMonic _ h.monic,h'.degree,h.degree]
  change (V z u v).leadingCoeff = 1
  rw [V,leadingCoeff_divByMonic_of_monic h.monic
    (degree_lt_degree (by rw [h.degree,hq]; decide)).le,
    leadingCoeff_divByMonic_of_monic h.monic
    (degree_lt_degree (by rw [h.degree,h'.degree]; decide)).le]
  exact h'.monic

theorem quotient_change :
    V z (u+s) (v+r) = V z u v ∧ P z (u+s) (v+r) = P z u v + delta z s r := by
  have hm := (D_top z).monic
  have he := (divByMonic_eq_zero_iff (p := delta z s r) hm).mpr
    (degree_lt_degree (by rw [(D_top z).degree]
                          exact ((pair_change (J_top z) (by decide) s r).2.2).trans_lt (by decide)))
  have hr : delta z s r %ₘ D z = delta z s r := by
    simpa only [he,mul_zero,add_zero] using modByMonic_add_div (delta z s r) (D z)
  unfold V P
  rw [shift,add_divByMonic,mul_divByMonic_cancel_left _ hm,add_divByMonic,he,
    add_zero,add_modByMonic,hr]
  exact ⟨rfl,rfl⟩

theorem residual_change :
    (P z (u+s) (v+r)).coeff 10 = (P z u v).coeff 10 + s ∧
    (P z (u+s) (v+r)).coeff 9 = (P z u v).coeff 9 + r ∧
    (P z (u+s) (v+r)).coeff 11 = (P z u v).coeff 11 := by
  obtain ⟨h₁,h₂,h₃⟩ := pair_change (J_top z) (by decide) s r
  rw [(quotient_change z u v s r).2,delta]
  refine ⟨by rw [coeff_add,h₁],by rw [coeff_add,h₂],?_⟩
  rw [coeff_add,coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h₃ (by decide)),add_zero]

end
end MultiplicationBudget.OrderedB
