module

public import RA18.WeightModel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Elementary Rayleigh maximization in the unbundled Euclidean
coordinates of the selection problem. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Index
open Matrix Finset
variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Every nontrivial linear combination of the two vectors has
strictly positive value. For a quadratic form this forces independence. -/
def Two (Q : (ι → ℝ) → ℝ) : Prop :=
  ∃ x y, ∀ a b : ℝ, a ≠ 0 ∨ b ≠ 0 → 0 < Q (a • x + b • y)

theorem euclid_smul (x : ι → ℝ) (a : ℝ) : sq (a • x) = a^2*sq x := by
  simp only [sq,Pi.smul_apply,smul_eq_mul,mul_pow,← mul_sum]

theorem euclid_sum (x y : ι → ℝ) (a b : ℝ) :
    sq (a • x + b • y) = a^2*sq x + b^2*sq y + 2*a*b*(x ⬝ᵥ y) := by
  simp only [sq,dotProduct,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_sum,
    ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

private theorem sphere : IsCompact {x : ι → ℝ | sq x = 1} := by
  refine (isCompact_closedBall (0 : ι → ℝ) 1).of_isClosed_subset ?_ ?_
  · exact isClosed_eq (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2)
      continuous_const
  intro x h
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have hu : x i^2 ≤ 1 := (single_le_sum (f := fun j => x j ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ i)).trans_eq h
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

private theorem normalized {x : ι → ℝ} (hx : x ≠ 0) :
    ∃ a : ℝ, a ≠ 0 ∧ sq (a • x) = 1 := by
  have hp := (sq_nonnegative x).lt_of_ne (Ne.symm fun h => hx ((sq_zero_iff x).mp h))
  exact ⟨(Real.sqrt (sq x))⁻¹,inv_ne_zero (Real.sqrt_pos.mpr hp).ne', by
    rw [euclid_smul,inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']⟩

theorem rayleigh (T : Matrix ι κ ℝ)
    (hp : ∃ x, sq x < sq (Tᵀ *ᵥ x)) :
    ∃ u : ι → ℝ, sq u = 1 ∧ 1 < sq (Tᵀ *ᵥ u) ∧
      ∀ x, sq (Tᵀ *ᵥ x) ≤ sq (Tᵀ *ᵥ u) * sq x := by
  obtain ⟨x,hx⟩ := hp
  have hn : x ≠ 0 := fun h => by simp [h,sq] at hx
  obtain ⟨a,ha,hz⟩ := normalized hn
  have hc : Continuous (fun y => sq (Tᵀ *ᵥ y)) :=
    continuous_finsetSum _ fun i _ => (continuous_finsetSum _ fun j _ =>
      continuous_const.mul (continuous_apply j)).pow 2
  obtain ⟨u,hu,hm⟩ := sphere.exists_isMaxOn ⟨a • x,hz⟩ hc.continuousOn
  refine ⟨u,hu,?_,fun y => ?_⟩
  · refine lt_of_lt_of_le ?_ (hm hz)
    change 1 < sq (Tᵀ *ᵥ (a • x))
    rw [← hz,mulVec_smul,euclid_smul,euclid_smul]
    exact mul_lt_mul_of_pos_left hx (sq_pos_of_ne_zero ha)
  by_cases hy : y = 0
  · simp [hy,sq]
  obtain ⟨b,hb,he⟩ := normalized hy
  have ht : sq (Tᵀ *ᵥ (b • y)) ≤ sq (Tᵀ *ᵥ u) := hm he
  rw [mulVec_smul,euclid_smul] at ht
  apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero hb)
  rw [mul_left_comm,← euclid_smul y b,he,mul_one]
  exact ht

theorem top_equation {T : Matrix ι κ ℝ} {u : ι → ℝ}
    (hu : sq u = 1) (hm : ∀ x, sq (Tᵀ *ᵥ x) ≤ sq (Tᵀ *ᵥ u) * sq x) :
    T *ᵥ (Tᵀ *ᵥ u) = sq (Tᵀ *ᵥ u) • u := by
  let q := sq (Tᵀ *ᵥ u)
  have hz (x : ι → ℝ) : x ⬝ᵥ (T *ᵥ (Tᵀ *ᵥ u)) = x ⬝ᵥ (q • u) := by
    rw [dotProduct_mulVec,← mulVec_transpose,dotProduct_smul,smul_eq_mul]
    let z := (Tᵀ *ᵥ x) ⬝ᵥ (Tᵀ *ᵥ u) - q*(x ⬝ᵥ u)
    by_contra hn
    have he : z ≠ 0 := sub_ne_zero.mpr hn
    let t := (q*sq x - sq (Tᵀ *ᵥ x)+1)/(2*z)
    have h := hm ((1:ℝ) • x+t • u)
    rw [mulVec_add,mulVec_smul,mulVec_smul,euclid_sum,euclid_sum,hu] at h
    have ht : 2*t*z = q*sq x - sq (Tᵀ *ᵥ x)+1 := by unfold t;field_simp
    unfold z q at ht
    linarith only [h,ht]
  classical
  funext i
  simpa using hz (Pi.single i 1)

end RA18.Weight.Index
