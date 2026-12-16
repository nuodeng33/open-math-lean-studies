import MAISO4Moments
/-! # Mixed moments and actual squared loss
Compute the own-coordinate cross term before tying. No differentiation
through ReLU or generic-position assumptions are needed. -/
open MeasureTheory Set
open scoped BigOperators Classical Topology
namespace MAIS.O4.Rank
noncomputable section

open SparseUniform O4FirstCap
variable {n m : ℕ} {S c : ℝ}


theorem relu_hom (x : ℝ) : x * relu x = relu x ^ 2 := by
  rcases le_total 0 x with hx|hx <;> simp [relu,hx,sq]

theorem relu_hom₂ (x : ℝ) : x * relu x ^ 2 = relu x ^ 3 := by
  calc
    _ = (x * relu x) * relu x := by ring
    _ = _ := by rw [relu_hom]; ring

theorem own_uniform {a : ℝ} (ha : a ≠ 0) (d : ℝ) :
    (∫ t, t * relu (a*t+d) ∂coordinateLaw 0) =
    relu (a+d) ^ 2 / (2*a) - (relu (a+d) ^ 3 - relu d ^ 3) / (6*a^2) := by
  apply mul_left_cancel₀ ha
  rw [← integral_const_mul]
  have he (t : ℝ) : a * (t * relu (a*t+d)) =
      relu (a*t+d)^2 - d * relu (a*t+d)^1 := by
    rw [← relu_hom (a*t+d)]
    ring
  simp_rw [he]
  rw [integral_sub (coordinate_integrable _ (by unfold relu; fun_prop))
    (coordinate_integrable _ (by unfold relu; fun_prop)), integral_const_mul,
    trunc_uniform 2 (by decide) ha d, trunc_uniform 1 (by decide) ha d]
  norm_num
  field_simp
  linarith only [relu_hom₂ (a+d),relu_hom₂ d]

def mixed (S : ℝ) (a : X m) (d : ℝ) (i : Fin m) :=
  ∫ x, x i * relu (affineRow a d x) ∂inputLaw m S

theorem mixed_step (hS : 0 ≤ S) (hu : S ≤ 1)
    (a : X (m+1)) (d : ℝ) (i : Fin (m+1)) :
    mixed S a d i = (1-S) *
      (if a i = 0 then moment S 1 (a ∘ i.succAbove) d / 2
      else moment S 2 (a ∘ i.succAbove) (a i+d) / (2*a i) -
        (moment S 3 (a ∘ i.succAbove) (a i+d) -
          moment S 3 (a ∘ i.succAbove) d) / (6*(a i)^2)) := by
  unfold mixed moment
  rw [integral_split_coord hS hu i (by unfold affineRow relu; fun_prop)]
  simp_rw [insert_affine, Fin.insertNth_apply_same]
  split_ifs with hi
  · rw [← integral_div, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    simp only [hi,zero_mul,zero_add,pow_one]
    rw [integral_mul_const,integral_coordinateLaw hS hu (by fun_prop),integral_id]
    ring
  · let g := a ∘ i.succAbove
    have h₁ := moment_integrable hS hu 2 g (a i+d)
    have h₂ := moment_integrable hS hu 3 g (a i+d)
    have h₃ := moment_integrable hS hu 3 g d
    rw [← integral_sub h₂ h₃,← integral_div,← integral_div,← integral_sub _ _,
      ← integral_const_mul]
    rotate_left
    · exact h₁.div_const _
    · exact (h₂.sub h₃).div_const _
    apply integral_congr_ae
    filter_upwards with y
    rw [split_law hS hu (by unfold relu; fun_prop),own_uniform hi]
    simp only [zero_mul,mul_zero,zero_add,g,affineRow,add_assoc]

theorem err_exact (hS : 0 ≤ S) (hu : S ≤ 1) (a : X m) (d : ℝ) (i : Fin m) :
    (∫ x, err a d i x ∂inputLaw m S) =
      (1-S)/3 - 2*mixed S a d i + moment S 2 a d := by
  have e (x : X m) : err a d i x =
      (x i)^2 - 2*(x i * relu (affineRow a d x)) + relu (affineRow a d x)^2 := by
    unfold err; ring
  simp_rw [e]
  have h₁ := input_integrable hS hu (f:=fun x : X m => (x i)^2) (by fun_prop)
  have h₂ := input_integrable hS hu (f:=fun x => 2*(x i*relu (affineRow a d x)))
    (by unfold affineRow relu; fun_prop)
  rw [integral_add _ (moment_integrable hS hu 2 a d),
    integral_sub h₁ h₂, integral_const_mul]
  rotate_left
  · exact h₁.sub h₂
  congr 2
  cases m with
  | zero => exact Fin.elim0 i
  | succ m =>
    letI := inputLaw_probability m hS hu
    rw [integral_split_coord hS hu i (by fun_prop)]
    simp only [Fin.insertNth_apply_same,integral_const]
    rw [integral_coordinateLaw hS hu (by fun_prop),integral_pow]
    norm_num
    ring

#print axioms mixed_step
#print axioms err_exact

end
end MAIS.O4.Rank
