import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace MF25.ReflectionOcticCramer

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Write the augmented matrix in blocks [L | -rhs]. Its signed maximal
minors, up to a common sign, are the pair (L.cramer rhs, L.det). -/
theorem denominator_free {R : Type*} [CommRing R] (L : Matrix ι ι R)
    (rhs z : ι → R) (e : R) (he : L *ᵥ z = e • rhs) (i : ι) :
    L.det * z i = e * (L.updateCol i rhs).det := by
  have h := congrArg L.adjugate.mulVec he
  rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec,
    mulVec_smul, ← cramer_eq_adjugate_mulVec] at h
  exact congrFun h i

variable {K : Type*} [Field K]

/-- Replacing column i does not affect a vector whose ith entry is zero. -/
private theorem pivot_kernel (L : Matrix ι ι K) (rhs y : ι → K) (i : ι)
    (hi : (L.updateCol i rhs).det ≠ 0) (hy : L *ᵥ y = 0) (hyi : y i = 0) : y = 0 := by
  let M := L.updateCol i rhs
  have hm : M *ᵥ y = L *ᵥ y := by
    funext r
    unfold mulVec dotProduct
    apply Finset.sum_congr rfl
    intro c _
    by_cases hc : c = i
    · rw [hc, hyi, mul_zero, mul_zero]
    · exact congrArg (fun a => a * y c) (updateCol_ne hc)
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hi
  calc
    y = M⁻¹ *ᵥ (M *ᵥ y) := by rw [mulVec_mulVec, M.nonsing_inv_mul hu, one_mulVec]
    _ = 0 := by rw [hm, hy, mulVec_zero]

/-- Every nonzero kernel vector is a nonzero multiple of the signed minors.
When det L vanishes, use a nonzero replacement minor as pivot instead. -/
theorem proportional (L : Matrix ι ι K) (rhs z : ι → K) (e : K)
    (he : L *ᵥ z = e • rhs) (hne : z ≠ 0 ∨ e ≠ 0)
    (hmin : L.det ≠ 0 ∨ ∃ i, (L.updateCol i rhs).det ≠ 0) :
    ∃ t : K, t ≠ 0 ∧ z = t • L.cramer rhs ∧ e = t * L.det := by
  have hprop : ∃ t : K, z = t • L.cramer rhs ∧ e = t * L.det := by
    by_cases hd : L.det = 0
    · obtain ⟨i, hi⟩ := hmin.resolve_left (not_not.mpr hd)
      have hzero := denominator_free L rhs z e he i
      rw [hd, zero_mul, eq_comm] at hzero
      have he0 := (mul_eq_zero.mp hzero).resolve_right hi
      let t := z i / L.cramer rhs i
      refine ⟨t, sub_eq_zero.mp ?_, by rw [hd, mul_zero, he0]⟩
      apply pivot_kernel L rhs _ i hi
      · rw [mulVec_sub, he, mulVec_smul, mulVec_cramer, he0, hd, zero_smul, smul_zero,
          sub_zero]
      · change z i - z i / L.cramer rhs i * L.cramer rhs i = 0
        rw [cramer_apply, div_mul_cancel₀ _ hi, sub_self]
    · refine ⟨e / L.det, ?_, (div_mul_cancel₀ _ hd).symm⟩
      funext i
      rw [Pi.smul_apply, smul_eq_mul, cramer_apply, div_mul_eq_mul_div, eq_div_iff hd,
        mul_comm (z i)]
      exact denominator_free L rhs z e he i
  obtain ⟨t, hz, ht⟩ := hprop
  refine ⟨t, ?_, hz, ht⟩
  intro h
  simp [hz, ht, h] at hne

#print axioms denominator_free
#print axioms pivot_kernel
#print axioms proportional

end MF25.ReflectionOcticCramer
