import TiltInverseFalling

namespace TiltInverse

open LinearMap

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
variable {E C G : Module.End ℚ V} {v : ℕ → V} {n : ℕ}

theorem many_steps (h : Falls E C n v) (i r : ℕ) (hr : i+r < n) :
    (E^r) (v i) = v (i+r) ∧
    ∃ a : ℚ, a ≠ 0 ∧ (C^r) (v (i+r)) = a • v i := by
  induction r with
  | zero => exact ⟨by rw [pow_zero,one_apply_eq_self,Nat.add_zero],1,one_ne_zero,
      by rw [pow_zero,one_apply_eq_self,Nat.add_zero,one_smul]⟩
  | succ r ih =>
    obtain ⟨he,a,ha,hc⟩ := ih (by omega)
    obtain ⟨he',b,hb,hc'⟩ := h (i+r) (by omega)
    rw [← Nat.add_assoc,pow_succ' E,pow_succ C,mul_apply_eq_comp,he,mul_apply_eq_comp,
      hc',map_smul,hc,smul_smul]
    exact ⟨he',b*a,mul_ne_zero hb ha,rfl⟩

theorem eigen (h : Falls E C n v) (i r : ℕ) (hr : i+r < n) :
    ∃ a : ℚ, a ≠ 0 ∧ (C^r * E^r) (v i) = a • v i := by
  obtain ⟨he,a,ha,hc⟩ := many_steps h i r hr
  rw [mul_apply_eq_comp,he]
  exact ⟨a,ha,hc⟩

end TiltInverse
