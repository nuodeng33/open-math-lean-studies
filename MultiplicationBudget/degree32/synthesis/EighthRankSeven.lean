import Mathlib.Tactic
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate

namespace MF25.EighthRankSeven

variable {F : Type*} [Field F]

/-- Unit factors do not affect the equality of the two finite orders. -/
theorem order_eq (v : AddValuation F (WithTop ℤ)) (π d A B : F)
    (hπ : π ≠ 0) (hd : d ≠ 0) (hA : v A = 0) (hB : v B = 0)
    (he : d ^ 2 * A = π ^ 2 * B) : v d = v π := by
  obtain ⟨D, hD⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr hd)
  obtain ⟨P, hP⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr hπ)
  have h := congrArg v he
  rw [v.map_mul, v.map_mul, hA, hB, add_zero, add_zero, v.map_pow, v.map_pow,
    two_nsmul, two_nsmul, ← hD, ← hP, ← WithTop.coe_add, ← WithTop.coe_add,
    WithTop.coe_inj] at h
  rw [← hD, ← hP, show D = P by omega]

theorem parity_obstruction (v : AddValuation F (WithTop ℤ)) (π d A B : F) (D P : ℤ)
    (hd : v d = ↑D) (hπ : v π = ↑P) (hA : v A = 0) (hB : v B = 0)
    (hD : Even D) (hP : Odd P) (he : d ^ 2 * A = π ^ 2 * B) : False := by
  have h := order_eq v π d A B (v.ne_top_iff.mp (by rw [hπ]; exact WithTop.coe_ne_top))
    (v.ne_top_iff.mp (by rw [hd]; exact WithTop.coe_ne_top)) hA hB he
  rw [hd, hπ, WithTop.coe_inj] at h
  obtain ⟨s, hs⟩ := hD
  obtain ⟨t, ht⟩ := hP
  omega

open Matrix

/-- Replace one column to make the determinant nonzero. If the adjugate
annihilates y, the corresponding Cramer coordinate vanishes, so the
solution also works with the original column. -/
theorem adjugate_nonzero_on_cokernel {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n F) (y : n → F) (hy : y ∉ Set.range M.mulVec)
    (hadj : M.adjugate ≠ 0) : M.adjugate *ᵥ y ≠ 0 := by
  intro hz
  obtain ⟨i, j, hij⟩ : ∃ i j, M.adjugate i j ≠ 0 := by
    by_contra! h
    exact hadj (Matrix.ext h)
  let N := M.updateCol i (Pi.single j 1)
  have hN : N.det ≠ 0 := by
    change (M.updateCol i (Pi.single j 1)).det ≠ 0
    rw [← cramer_apply, cramer_eq_adjugate_mulVec, mulVec_single_one]
    exact hij
  have hi : N.cramer y i = 0 := by
    unfold N
    rw [cramer_apply, updateCol_idem, ← cramer_apply, cramer_eq_adjugate_mulVec, hz]
    rfl
  have he : M *ᵥ N.cramer y = N *ᵥ N.cramer y := by
    funext r
    unfold mulVec dotProduct
    apply Finset.sum_congr rfl
    intro c _
    by_cases hc : c = i
    · rw [hc, hi, mul_zero, mul_zero]
    · exact congrArg (fun z => z * N.cramer y c) (updateCol_ne hc).symm
  apply hy
  refine ⟨N.det⁻¹ • N.cramer y, ?_⟩
  rw [mulVec_smul, he, mulVec_cramer, inv_smul_smul₀ hN]

#print axioms order_eq
#print axioms parity_obstruction
#print axioms adjugate_nonzero_on_cokernel

end MF25.EighthRankSeven
