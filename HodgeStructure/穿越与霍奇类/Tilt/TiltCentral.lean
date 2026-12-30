import TiltMove

namespace TiltChoice
open Matrix Finset
noncomputable section
open PeriodMotion

variable {C : Table}

theorem commute_form {P : Table} (hP : Pᵀ = -P) (h : (P*C)ᵀ = -(P*C)) :
    Cᵀ * P = P * C := by
  rw [transpose_mul,hP,mul_neg,neg_inj] at h
  exact h

theorem commute_word (hc : (rot * C)ᵀ = -(rot * C)) (i : Idx)
    (hi : (Γ i * rot * C)ᵀ = -(Γ i * rot * C)) :
    Cᵀ * Γ i = Γ i * Cᵀ := by
  have h : Cᵀ * Γ i * rot = Γ i * Cᵀ * rot := by
    rw [mul_assoc,commute_form (alternating i) hi, mul_assoc,mul_assoc,commute_form skewRot hc]
  have he := congrArg (fun A => A * rot) h
  rwa [mul_assoc,mul_assoc (Γ i * Cᵀ),rotateTwice,mul_neg_one,mul_neg_one,neg_inj] at he

theorem common_scalar (hc : (rot * C)ᵀ = -(rot * C))
    (hi : ∀ i, (Γ i * rot * C)ᵀ = -(Γ i * rot * C)) :
    C = C 0 0 • (1 : Table) := by
  have h := congrArg Matrix.transpose (centralizer (fun i => commute_word hc i (hi i)))
  simpa [transpose_smul] using h

theorem unique_ratio (C D : Table) (h : Γ 1 * C = Γ 1 * D) : C = D := by
  have he := congrArg (fun A => Γ 1 * A) h
  rwa [← mul_assoc,← mul_assoc,square1,neg_one_mul,neg_one_mul,neg_inj] at he

theorem from_tilt {T F : Table} (r s : ℚ) (hs : s ≠ 0)
    (h : r • (rot*C) + s • T = (r • rot + s • F) * C) :
    T = F * C := by
  rw [add_mul,smul_mul_assoc,smul_mul_assoc,add_right_inj] at h
  exact smul_right_injective _ hs h

end
end TiltChoice
