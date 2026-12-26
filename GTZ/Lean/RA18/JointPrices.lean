module

public import RA18.JointRate
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FunProp

/-! One nonnegative ensemble represents the unit price at every label
and the vector equations forced by varying each row.  -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight
open Matrix Finset
variable {ι : Type} [Fintype ι] {r s n : ℕ}
    {A : Matrix ι (Fin r) ℝ} {B : Matrix ι (Fin s) ℝ} {w : ι → ℝ}

open Filter Topology
open scoped Classical
namespace Joint

variable {z : ↥(tightSets A w) → Fin r → ℝ}
    {p : Option ↥(tightSets A w) → ℝ}

theorem scalar_row (he : ∀ k, ∑ o, p o * table A w z o k = 0) (i : ι) :
    ∑ S, p (some S) * ((A *ᵥ z S) i)^2 = p none := by
  have h := he (i,none)
  rw [Fintype.sum_option] at h
  simp only [table,of_apply,Option.elim_some,Option.elim_none] at h
  linarith

theorem unit_cost (ha : Function.Injective A.mulVec)
    (hz : ∀ S, z S ≠ 0) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (he : ∀ k, ∑ o, p o * table A w z o k = 0) : 0 < p none := by
  by_contra! h
  have h₀ := le_antisymm h (hp none)
  have h₁ (S) : p (some S) = 0 := by
    have hx : A *ᵥ z S ≠ 0 := fun h => hz S (ha (h.trans A.mulVec_zero.symm))
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    have hy := (scalar_row he i).trans h₀
    exact (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
      (fun j _ => mul_nonneg (hp (some j)) (sq_nonneg _))).mp hy S (mem_univ _))).resolve_right
        (pow_ne_zero _ hi)
  rw [Fintype.sum_option,h₀] at hs
  simp [h₁] at hs

theorem vector_row (he : ∀ k, ∑ o, p o * table A w z o k = 0) (i : ι) (j : Fin r) :
    ∑ S, p (some S) * (select S.val w i * (A *ᵥ z S) i * z S j) = 0 := by
  have h := he (i,some j)
  rw [Fintype.sum_option] at h
  simp only [table,of_apply,Option.elim_some,Option.elim_none,mul_zero,zero_add] at h
  have hq : ∑ S, p (some S) * (-2 * select S.val w i * (A *ᵥ z S) i * z S j) =
      -2 * (∑ S, p (some S) * (select S.val w i * (A *ᵥ z S) i * z S j)) := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [hq] at h
  linarith

structure Certificate (A : Matrix ι (Fin r) ℝ) (w : ι → ℝ)
    (z : ↥(tightSets A w) → Fin r → ℝ) (p : ↥(tightSets A w) → ℝ) : Prop where
  nonneg : ∀ S, 0 ≤ p S
  unit : ∀ i, ∑ S, p S * ((A *ᵥ z S) i)^2 = 1
  balance : ∀ i j, ∑ S, p S * (select S.val w i * (A *ᵥ z S) i * z S j) = 0

theorem certificate (hm : Minimum A w)
    (hz : ∀ S, z S ≠ 0 ∧ gap A w S.val (z S) = 0) :
    ∃ p, Certificate A w z p := by
  obtain ⟨p,hp,hs,he⟩ := table_prices hm z hz
  have h₀ := unit_cost hm.full (fun S => (hz S).1) hp hs he
  refine ⟨fun S => (p none)⁻¹ * p (some S), fun S => mul_nonneg
    (inv_nonneg.mpr h₀.le) (hp _),fun i => ?_,fun i j => ?_⟩
  · simp only [mul_assoc,← mul_sum, scalar_row he, inv_mul_cancel₀ h₀.ne']
  have h := vector_row he i j
  simp only [mul_assoc] at h
  simp only [mul_assoc,← mul_sum,h,mul_zero]

end Joint
end RA18.Weight
