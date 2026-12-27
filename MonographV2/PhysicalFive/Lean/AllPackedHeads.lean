import StructureCompetition.Physical45.PackedHeads

noncomputable section
open Set Filter Topology Polynomial
open scoped Polynomial
namespace StructureCompetition.Physical45.Radial
open Marks45
set_option maxHeartbeats 400000

/-- Vary the product of reciprocal positions with every other original
chart coordinate unchanged. The packed factors are affine in this product. -/
def withPi (z : Chart) (p : ℝ) : Chart := (z.1,z.2.1,z.2.2.1,z.2.2.2.1,p)
lemma P₀_withPi (t U : ℝ[X]) (z : Chart) (p : ℝ) : P₀ t U (withPi z p) = P₀ t U z := rfl
lemma P₁_withPi (t U : ℝ[X]) (z : Chart) (p : ℝ) : P₁ t U (withPi z p) = P₁ t U z := rfl
lemma P₂_withPi (t U : ℝ[X]) (z : Chart) (p : ℝ) : P₂ t U (withPi z p) = P₂ t U z := rfl
lemma P₃_withPi (t U : ℝ[X]) (z : Chart) (p : ℝ) : P₃ t U (withPi z p) = P₃ t U z := rfl
lemma lo_pi_affine (z : Chart) (n : ℕ) (p : ℝ) :
    lo z n = lo (withPi z p) n + (p - z.2.2.2.2) *
      (lo (withPi z (p-1)) n - lo (withPi z p) n) := by
  simp only [lo,G,coeff_sub,coeff_C_mul,P₀_withPi,P₂_withPi,P₃_withPi]
  simp only [withPi]
  ring
lemma hi_pi_affine (z : Chart) (n : ℕ) (p : ℝ) :
    hi z n = hi (withPi z p) n + (p - z.2.2.2.2) *
      (hi (withPi z (p-1)) n - hi (withPi z p) n) := by
  simp only [hi,F,G,coeff_sub,coeff_add,coeff_C_mul,P₀_withPi,P₁_withPi,P₂_withPi,P₃_withPi]
  simp only [withPi]
  ring

lemma disc_positive_pair (z : Chart) :
    0 < discriminant (withPi z (z.2.2.2.1^2/4-1)) ∧
    0 < discriminant (withPi z (z.2.2.2.1^2/4-1-1)) := by
  simp only [discriminant,withPi]
  constructor <;> linarith
lemma head_5_all (z : Chart) :
    lo z 5 = 1 ∧ hi z 5 = (0) - z.1 8*(1) := by
  let p := z.2.2.2.1^2/4-1
  have h₀ := head_5 (disc_positive_pair z).1
  have h₁ := head_5 (disc_positive_pair z).2
  change lo (withPi z p) 5 = _ ∧ hi (withPi z p) 5 = _ at h₀
  change lo (withPi z (p-1)) 5 = _ ∧ hi (withPi z (p-1)) 5 = _ at h₁
  constructor
  · rw [lo_pi_affine z 5 p,h₀.1,h₁.1]
    simp
  · rw [hi_pi_affine z 5 p,h₀.2,h₁.2]
    simp [withPi]
#print axioms head_5_all
lemma head_6_all (z : Chart) :
    lo z 6 = 0 ∧ hi z 6 = (1) - z.1 8*(0) := by
  let p := z.2.2.2.1^2/4-1
  have h₀ := head_6 (disc_positive_pair z).1
  have h₁ := head_6 (disc_positive_pair z).2
  change lo (withPi z p) 6 = _ ∧ hi (withPi z p) 6 = _ at h₀
  change lo (withPi z (p-1)) 6 = _ ∧ hi (withPi z (p-1)) 6 = _ at h₁
  constructor
  · rw [lo_pi_affine z 6 p,h₀.1,h₁.1]
    simp
  · rw [hi_pi_affine z 6 p,h₀.2,h₁.2]
    simp [withPi]
#print axioms head_6_all
lemma head_16_all (z : Chart) :
    lo z 16 = z.1 0 + z.1 1 ∧ hi z 16 = (2*z.1 2) - z.1 8*(z.1 0 + z.1 1) := by
  let p := z.2.2.2.1^2/4-1
  have h₀ := head_16 (disc_positive_pair z).1
  have h₁ := head_16 (disc_positive_pair z).2
  change lo (withPi z p) 16 = _ ∧ hi (withPi z p) 16 = _ at h₀
  change lo (withPi z (p-1)) 16 = _ ∧ hi (withPi z (p-1)) 16 = _ at h₁
  constructor
  · rw [lo_pi_affine z 16 p,h₀.1,h₁.1]
    simp [withPi]
  · rw [hi_pi_affine z 16 p,h₀.2,h₁.2]
    simp [withPi]
#print axioms head_16_all
lemma head_17_all (z : Chart) :
    lo z 17 = 0 ∧ hi z 17 = (2*z.1 1) - z.1 8*(0) := by
  let p := z.2.2.2.1^2/4-1
  have h₀ := head_17 (disc_positive_pair z).1
  have h₁ := head_17 (disc_positive_pair z).2
  change lo (withPi z p) 17 = _ ∧ hi (withPi z p) 17 = _ at h₀
  change lo (withPi z (p-1)) 17 = _ ∧ hi (withPi z (p-1)) 17 = _ at h₁
  constructor
  · rw [lo_pi_affine z 17 p,h₀.1,h₁.1]
    simp
  · rw [hi_pi_affine z 17 p,h₀.2,h₁.2]
    simp [withPi]
#print axioms head_17_all
lemma head_28_all (z : Chart) :
    lo z 28 = z.1 3 + z.1 4 ∧ hi z 28 = (z.1 1^2 + 2*z.1 5) - z.1 8*(z.1 3 + z.1 4) := by
  let p := z.2.2.2.1^2/4-1
  have h₀ := head_28 (disc_positive_pair z).1
  have h₁ := head_28 (disc_positive_pair z).2
  change lo (withPi z p) 28 = _ ∧ hi (withPi z p) 28 = _ at h₀
  change lo (withPi z (p-1)) 28 = _ ∧ hi (withPi z (p-1)) 28 = _ at h₁
  constructor
  · rw [lo_pi_affine z 28 p,h₀.1,h₁.1]
    simp [withPi]
  · rw [hi_pi_affine z 28 p,h₀.2,h₁.2]
    simp [withPi]
#print axioms head_28_all
lemma head_29_all (z : Chart) :
    lo z 29 = 0 ∧ hi z 29 = (2*z.1 4) - z.1 8*(0) := by
  let p := z.2.2.2.1^2/4-1
  have h₀ := head_29 (disc_positive_pair z).1
  have h₁ := head_29 (disc_positive_pair z).2
  change lo (withPi z p) 29 = _ ∧ hi (withPi z p) 29 = _ at h₀
  change lo (withPi z (p-1)) 29 = _ ∧ hi (withPi z (p-1)) 29 = _ at h₁
  constructor
  · rw [lo_pi_affine z 29 p,h₀.1,h₁.1]
    simp
  · rw [hi_pi_affine z 29 p,h₀.2,h₁.2]
    simp [withPi]
#print axioms head_29_all
lemma head_39_all (z : Chart) :
    lo z 39 = -2*z.1 0*z.1 3 + 2*z.1 0*z.1 4 + 2*z.1 1*z.1 3 + 2*z.1 6 ∧ hi z 39 = (2*z.1 1*z.1 5 + 2*z.1 2*z.1 4 + 2*z.1 7) - z.1 8*(-2*z.1 0*z.1 3 + 2*z.1 0*z.1 4 + 2*z.1 1*z.1 3 + 2*z.1 6) := by
  let p := z.2.2.2.1^2/4-1
  have h₀ := head_39 (disc_positive_pair z).1
  have h₁ := head_39 (disc_positive_pair z).2
  change lo (withPi z p) 39 = _ ∧ hi (withPi z p) 39 = _ at h₀
  change lo (withPi z (p-1)) 39 = _ ∧ hi (withPi z (p-1)) 39 = _ at h₁
  constructor
  · rw [lo_pi_affine z 39 p,h₀.1,h₁.1]
    simp [withPi]
  · rw [hi_pi_affine z 39 p,h₀.2,h₁.2]
    simp [withPi]
#print axioms head_39_all
lemma head_40_all (z : Chart) :
    lo z 40 = 0 ∧ hi z 40 = (-4*z.1 0*z.1 3 + 2*z.1 0*z.1 4 + 2*z.1 1*z.1 3 + 2*z.1 1*z.1 4 + 2*z.1 6) - z.1 8*(0) := by
  let p := z.2.2.2.1^2/4-1
  have h₀ := head_40 (disc_positive_pair z).1
  have h₁ := head_40 (disc_positive_pair z).2
  change lo (withPi z p) 40 = _ ∧ hi (withPi z p) 40 = _ at h₀
  change lo (withPi z (p-1)) 40 = _ ∧ hi (withPi z (p-1)) 40 = _ at h₁
  constructor
  · rw [lo_pi_affine z 40 p,h₀.1,h₁.1]
    simp
  · rw [hi_pi_affine z 40 p,h₀.2,h₁.2]
    simp [withPi]
#print axioms head_40_all
lemma head_41_all (z : Chart) :
    lo z 41 = 0 ∧ hi z 41 = (0) - z.1 8*(0) := by
  let p := z.2.2.2.1^2/4-1
  have h₀ := head_41 (disc_positive_pair z).1
  have h₁ := head_41 (disc_positive_pair z).2
  change lo (withPi z p) 41 = _ ∧ hi (withPi z p) 41 = _ at h₀
  change lo (withPi z (p-1)) 41 = _ ∧ hi (withPi z (p-1)) 41 = _ at h₁
  constructor
  · rw [lo_pi_affine z 41 p,h₀.1,h₁.1]
    simp
  · rw [hi_pi_affine z 41 p,h₀.2,h₁.2]
    simp [withPi]
#print axioms head_41_all
end StructureCompetition.Physical45.Radial
