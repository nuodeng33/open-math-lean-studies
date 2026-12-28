module

public import StructureCompetition.SignedGluing.SharpFamily

/-!
# Original radial and scaled parameters

SIGNED-GLUING.md §3. Let the original residue be η and let e>0.
The endpoint parameters are η/(|η|+e) and the prescribed sign, with
positive sign chosen at zero.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

def endpointSign (η : ℝ) := if η < 0 then (-1:ℝ) else 1
def radius (η e : ℝ) := √(|η|+e)
def leftScale (η e : ℝ) := η/(radius η e)^2
def sharpExample (η e : ℝ) :=
  signedParams (radius η e) (leftScale η e) (endpointSign η)

variable {η e : ℝ}

theorem radial_pos (η : ℝ) (he : 0 < e) : 0 < radius η e := by
  unfold radius
  positivity

theorem radial_sq (η : ℝ) (he : 0 < e) : (radius η e)^2 = |η|+e :=
  Real.sq_sqrt (by positivity)

theorem endpoint_abs (η : ℝ) : |endpointSign η| = 1 := by
  unfold endpointSign
  split <;> norm_num

theorem scale_bound_left (η : ℝ) (he : 0 < e) : |leftScale η e| ≤ 1 := by
  rw [leftScale,abs_div,abs_sq,radial_sq η he,div_le_iff₀ (by positivity)]
  linarith only [he]

theorem left_residue (η : ℝ) (he : 0 < e) : (sharpExample η e).1 = η :=
  div_mul_cancel₀ _ (pow_ne_zero _ (radial_pos η he).ne')

theorem scale_side (η : ℝ) (he : 0 < e) :
    sameSign (leftScale η e) (endpointSign η) ∧
    |leftScale η e| + |endpointSign η-leftScale η e| = 1 := by
  have hb := abs_le.mp (scale_bound_left η he)
  unfold endpointSign
  split
  next hn =>
    have h : leftScale η e ≤ 0 := div_nonpos_of_nonpos_of_nonneg hn.le (sq_nonneg _)
    refine ⟨⟨false,neg_nonneg.mpr h,by norm_num [orient]⟩,?_⟩
    rw [abs_of_nonpos h,abs_of_nonpos (sub_nonpos.mpr hb.1)]
    ring
  next hn =>
    have h : 0 ≤ leftScale η e := div_nonneg (le_of_not_gt hn) (sq_nonneg _)
    refine ⟨⟨true,h,zero_le_one⟩,?_⟩
    rw [abs_of_nonneg h,abs_of_nonneg (sub_nonneg.mpr hb.2)]
    ring

theorem scale_gap (η : ℝ) (he : 0 < e) :
    |endpointSign η-leftScale η e| * (radius η e)^2 = e ∧
    |endpointSign η-leftScale η e| * radius η e = e/radius η e := by
  have hl := (scale_side η he).2
  have h₁ : |leftScale η e| * (radius η e)^2 = |η| := by
    rw [leftScale,abs_div,abs_sq,div_mul_cancel₀ _ (pow_ne_zero _ (radial_pos η he).ne')]
  have h₂ := congrArg (fun t : ℝ => t*(radius η e)^2) hl
  have hx : |endpointSign η-leftScale η e| * (radius η e)^2 = e := by
    linarith only [h₁,h₂,radial_sq η he]
  exact ⟨hx,by rw [eq_div_iff (radial_pos η he).ne',mul_assoc,← pow_two,hx]⟩

end
end StructureCompetition.SignedGluing
