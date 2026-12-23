module

public import StructureCompetition.SignedGluing.Orientation

/-!
# Transporting the reciprocal parameter at either scale

SIGNED-GLUING.md §2. For s at most r, keep the ratio p/s if it
exceeds r. Otherwise choose the common cutoff r.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

variable {s r p : ℝ}

theorem transport_ratio (hs : 0 < s) (hr : s ≤ r) (hp : 0 ≤ p) :
    ∃ t : ℝ, 0 < t ∧ t ≤ r ∧ |t-s| ≤ |r^2-p|/r ∧
      |r^2/t-p/s| ≤ |r^2-p|/r := by
  have hr' := hs.trans_le hr
  rcases le_total (r*s) p with h|h
  · have hp' := (mul_pos hr' hs).trans_le h
    refine ⟨r^2*s/p,by positivity,?_,?_,?_⟩
    · rw [div_le_iff₀ hp']
      nlinarith only [mul_le_mul_of_nonneg_left h hr'.le]
    · rw [show r^2*s/p-s=(r^2-p)*s/p by field_simp,
        abs_div,abs_mul,abs_of_pos hs,abs_of_pos hp',div_le_div_iff₀ hp' hr']
      nlinarith only [mul_le_mul_of_nonneg_left h (abs_nonneg (r^2-p))]
    rw [show r^2/(r^2*s/p)=p/s by field_simp,sub_self,abs_zero]
    positivity
  refine ⟨r,hr',le_rfl,?_,?_⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr hr),le_div_iff₀ hr']
    linarith only [h,le_abs_self (r^2-p)]
  have h₁ := (div_le_iff₀ hs).mpr h
  have h₂ := div_le_div_of_nonneg_left hp hs hr
  rw [show r^2/r=r by field_simp,abs_of_nonneg (sub_nonneg.mpr h₁),
    le_div_iff₀ hr']
  linarith only [(div_le_iff₀ hr').mp h₂,le_abs_self (r^2-p)]

theorem signed_ratio {a η e : ℝ} {σ : Bool} (ha : 0 ≤ orient σ a)
    (hs : 0 < s) (hr : s ≤ √(max |η| e)) :
    ∃ t : ℝ, 0 < t ∧ t ≤ √(max |η| e) ∧
      |t-s| ≤ |choice σ η e-a|/√(max |η| e) ∧
      |choice σ η e/t-a/s| ≤ |choice σ η e-a|/√(max |η| e) := by
  obtain ⟨t,ht,ht',hd,hq⟩ := transport_ratio hs hr (abs_nonneg a)
  rw [Real.sq_sqrt ((abs_nonneg η).trans (le_max_left _ _))] at hd hq
  refine ⟨t,ht,ht',?_,?_⟩
  · rw [choice,side_distance ha]
    exact hd
  rw [choice,side_distance ha]
  conv_lhs => rhs; rhs; lhs; rw [← same_side ha]
  rw [show orient σ (max |η| e)/t-orient σ |a|/s =
      orient σ (max |η| e/t-|a|/s) by
        cases σ <;> simp [orient]
        ring,orient_abs]
  exact hq

end
end StructureCompetition.SignedGluing
