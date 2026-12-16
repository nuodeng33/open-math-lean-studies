import MAISO4Truncated
/-! # Exact sparse-uniform truncated power moments
Integrate one coordinate at a time. Every division is guarded, so an identically
zero slope (including a dead feature) causes no exceptional cases downstream. -/
open MeasureTheory Set
open scoped BigOperators Classical Topology
namespace MAIS.O4.Rank
noncomputable section

open SparseUniform O4FirstCap
variable {n m : ℕ} {S c : ℝ}


def moment (S : ℝ) (p : ℕ) (a : X m) (d : ℝ) :=
  ∫ x, relu (affineRow a d x) ^ p ∂inputLaw m S

theorem moment_zero (hS : 0 ≤ S) (hu : S ≤ 1) (p : ℕ) (a : X 0) (d : ℝ) :
    moment S p a d = relu d ^ p := by
  letI := inputLaw_probability 0 hS hu
  simp [moment,affineRow]

theorem moment_integrable (hS : 0 ≤ S) (hu : S ≤ 1) (p : ℕ) (a : X m) (d : ℝ) :
    Integrable (fun x => relu (affineRow a d x) ^ p) (inputLaw m S) :=
  input_integrable hS hu (by unfold affineRow relu; fun_prop)

theorem insert_affine (a : X (m+1)) (d : ℝ) (i : Fin (m+1)) (y : X m) (t : ℝ) :
    affineRow a d (Fin.insertNth i t y) = a i*t + affineRow (a ∘ i.succAbove) d y := by
  unfold affineRow
  rw [Fin.sum_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,Function.comp_apply]
  ring

theorem split_law (hS : 0 ≤ S) (hu : S ≤ 1) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ t, f t ∂coordinateLaw S) =
      S * f 0 + (1-S)*(∫ t, f t ∂coordinateLaw 0) := by
  rw [integral_coordinateLaw hS hu hf,integral_coordinateLaw le_rfl zero_le_one hf]
  ring

theorem moment_step (hS : 0 ≤ S) (hu : S ≤ 1) {p : ℕ} (hp : 0 < p)
    (a : X (m+1)) (d : ℝ) (i : Fin (m+1)) :
    moment S p a d =
      if a i = 0 then moment S p (a ∘ i.succAbove) d
      else S * moment S p (a ∘ i.succAbove) d + (1-S) *
        ((moment S (p+1) (a ∘ i.succAbove) (a i+d) -
          moment S (p+1) (a ∘ i.succAbove) d) / (((p:ℝ)+1)*a i)) := by
  letI := coordinateLaw_probability hS hu
  unfold moment
  rw [integral_split_coord hS hu i (by unfold affineRow relu; fun_prop)]
  simp_rw [insert_affine]
  split_ifs with hi
  · simp [hi]
  · let g := a ∘ i.succAbove
    have h₁ := moment_integrable hS hu (p+1) g (a i+d)
    have h₂ := moment_integrable hS hu (p+1) g d
    rw [← integral_sub h₁ h₂,← integral_div,← integral_const_mul,← integral_const_mul,
      ← integral_add _ _]
    rotate_left
    · exact (moment_integrable hS hu p g d).const_mul S
    · exact ((h₁.sub h₂).div_const _).const_mul _
    apply integral_congr_ae
    filter_upwards with y
    rw [split_law hS hu (by unfold relu; fun_prop),trunc_uniform p hp hi]
    simp only [mul_zero,zero_add,g,affineRow,add_assoc]
#print axioms moment_step

end
end MAIS.O4.Rank
