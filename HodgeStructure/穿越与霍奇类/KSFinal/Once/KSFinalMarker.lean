import KSFinalWordAverage

namespace KSFinal
noncomputable section

variable {K A I : Type*} [Field K] [Ring A] [Algebra K A]

variable {r : ℕ} {Z : Subalgebra K A} {L : A →ₗ[K] K}


/-- Negative sign for the marked line. No choice of square root is made. -/
def lineMask (e : A) (ν : K) : Module.End K A :=
  (2:K)⁻¹ • (1 - ν⁻¹ • ((LinearMap.mulRight K e).comp (LinearMap.mulLeft K e)))

theorem lineMask_val (e : A) (ν : K) (x : A) :
    lineMask e ν x = (2:K)⁻¹ • (x - ν⁻¹ • (e*x*e)) := rfl

theorem lineMask_homogeneous (e : A) (ν c : K) (hc : c ≠ 0) :
    lineMask (c • e) (c^2 * ν) = lineMask e ν := by
  apply LinearMap.ext
  intro x
  rw [lineMask_val,lineMask_val,smul_mul_assoc,mul_smul_comm,smul_mul_assoc,smul_smul c c,
    ← sq,mul_inv_rev,← smul_smul,inv_smul_smul₀ (pow_ne_zero 2 hc)]

namespace Family

variable (F : Family K I A) [DecidableEq I] [Fintype I] [CharZero K]

omit [DecidableEq I] [Fintype I] [CharZero K] in
theorem line_conj (j : I) (x : A) :
    lineMask (F.E j) (F.ν j) x = (2:K)⁻¹ • (x - F.τ j x) := by
  rw [lineMask_val]
  change _ = (2:K)⁻¹ • (x - F.E j * (x * ((F.ν j)⁻¹ • F.E j)))
  rw [mul_smul_comm,mul_smul_comm,mul_assoc]

omit [Fintype I] in
theorem line_sign (j : I) (s : Finset I) (x : A) (hx : F.signs s x) :
    lineMask (F.E j) (F.ν j) x = if j ∈ s then x else 0 := by
  rw [F.line_conj,hx j]
  split
  · rw [sub_neg_eq_add,← two_smul K,inv_smul_smul₀ (by norm_num : (2:K) ≠ 0)]
  · rw [sub_self,smul_zero]

end Family

end
end KSFinal
