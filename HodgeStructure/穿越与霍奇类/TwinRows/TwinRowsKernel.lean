import TwinRowsAway

namespace TwinRows

open Finset Function Filter Topology
open scoped Classical

variable {P I J H : Type*} [AddCommGroup H] [Module ℝ H]
  (f : P → H →ₗ[ℝ] ℝ) (a : P → ℝ)

variable (u w : H →ₗ[ℝ] ℝ)

theorem normalized (hu : u ≠ 0) : ∃ z, u z = 1 := by
  have : ∃ z, u z ≠ 0 := by
    by_contra! h
    exact hu (LinearMap.ext h)
  obtain ⟨z,hz⟩ := this
  exact ⟨(u z)⁻¹ • z,by rw [map_smul, smul_eq_mul,inv_mul_cancel₀ hz]⟩

theorem transverse (hu : u ≠ 0) (hw : w ≠ 0)
    (h : ¬ ∃ r : ℝ, r ≠ 0 ∧ w = r • u) : ∃ v, u v = 0 ∧ w v = 1 := by
  obtain ⟨z,hz⟩ := normalized u hu
  obtain ⟨q,hq⟩ : ∃ q, u q = 0 ∧ w q ≠ 0 := by
    by_contra! hc
    have he : w = w z • u := by
      ext x
      have hd := hc (x - (u x) • z) (by simp [hz])
      simpa [mul_comm, sub_eq_zero] using hd
    exact h ⟨w z,by intro h0; rw [h0,zero_smul] at he; exact hw he,he⟩
  exact ⟨(w q)⁻¹ • q,by simp [hq.1],by simp [hq.2]⟩

end TwinRows
