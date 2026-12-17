module

public import MAISBalancedMinimum

@[expose] public section

/-! A triangular cutoff controls the midpoint defect without differentiating under an integral. -/
open Set MeasureTheory
open scoped Interval
namespace MAIS.AlignmentFrontier.Tied.Pair
noncomputable section
variable {z D w A t : ℝ}

def tent (z D : ℝ) : ℝ := relu (z+D) + relu (z-D) - 2*relu z
def primitive (z D : ℝ) : ℝ := (relu (z+D)^2 + relu (z-D)^2 - 2*relu z^2)/2

theorem tent_eq (hD : 0 ≤ D) (z : ℝ) : tent z D = max 0 (D - |z|) := by
  unfold tent relu
  rcases le_total 0 z with h|h
  · rw [abs_of_nonneg h]
    simp only [max_def]; split_ifs <;> linarith
  · rw [abs_of_nonpos h]
    simp only [max_def]
    split_ifs <;> linarith

theorem tent_nonneg (hD : 0 ≤ D) (z : ℝ) : 0 ≤ tent z D := by
  rw [tent_eq hD]; exact le_max_left _ _

theorem tent_mono (hw : |w| ≤ D) (z : ℝ) : tent z w ≤ tent z D := by
  rw [show tent z w = tent z |w| by
    rcases le_total 0 w with h|h
    · rw [abs_of_nonneg h]
    · simp only [tent,abs_of_nonpos h,sub_neg_eq_add,← sub_eq_add_neg, add_comm (relu (z-w))] ]
  rw [tent_eq (abs_nonneg _),tent_eq ((abs_nonneg w).trans hw)]
  exact max_le_max le_rfl (sub_le_sub_right hw _)

theorem primitive_bounds (hD : 0 ≤ D) (z : ℝ) :
    0 ≤ primitive z D ∧ primitive z D ≤ D^2 := by
  unfold primitive relu
  rcases le_total 0 z with h|h
  · rw [max_eq_right h,max_eq_right (add_nonneg h hD)]
    rcases le_total 0 (z-D) with hz|hz
    · rw [max_eq_right hz]
      constructor <;> nlinarith [sq_nonneg D]
    · rw [max_eq_left hz]
      constructor <;> nlinarith [sq_nonneg (z-D),mul_nonneg h (show 0 ≤ D-z by linarith)]
  · rw [max_eq_left h,max_eq_left (show z-D ≤ 0 by linarith)]
    rcases le_total 0 (z+D) with hz|hz
    · rw [max_eq_right hz]
      constructor <;> nlinarith [sq_nonneg (z+D),mul_nonpos_of_nonpos_of_nonneg h hz]
    · rw [max_eq_left hz]
      constructor <;> nlinarith [sq_nonneg D]

theorem dprimitive (D z : ℝ) : HasDerivAt (fun x => primitive x D) (tent z D) z := by
  unfold primitive tent
  have h := dx2 0 z
  simp only [add_zero] at h
  simp only [sub_eq_add_neg z D]
  convert (((dx2 D z).add (dx2 (-D) z)).sub (h.const_mul 2)).div_const 2 using 1
  ring

theorem int_tent (hD : 0 ≤ D) (hA : 1/2 ≤ A ∨ A ≤ -1/2) (b t : ℝ) :
    (∫ x in (0:ℝ)..t, tent (A*x+b) D) ≤ 2*D^2 := by
  have hA' : A ≠ 0 := by rcases hA with h|h <;> linarith
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => primitive (A*x+b) D / A) _
    (by apply Continuous.intervalIntegrable; unfold tent relu; fun_prop)]
  · rw [mul_zero,zero_add,← sub_div]
    have h₁ := primitive_bounds hD (A*t+b)
    have h₂ := primitive_bounds hD b
    rcases hA with h|h
    · rw [div_le_iff₀ (by linarith : 0 < A)]
      nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg D)]
    · rw [div_le_iff_of_neg (by linarith : A < 0)]
      nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg D)]
  · intro x _
    convert ((dprimitive D (A*x+b)).comp x
      (((hasDerivAt_id' x).const_mul A).add_const b)).div_const A using 1
    all_goals simp [Function.comp_def, hA']

#print axioms int_tent

def cost (x z : ℝ) : ℝ := (x - relu z)^2

theorem midpoint (x z w D : ℝ) (hx : 0 ≤ x) (hw : |w| ≤ D) :
    - 2*x*tent z D ≤ cost x (z+w) + cost x (z-w) - 2*cost x z := by
  have h₁ := tent_mono hw z
  have h₂ := (tent_nonneg (abs_nonneg w) z)
  have ht : 0 ≤ tent z w := by
    rcases le_total 0 w with h|h
    · exact tent_nonneg h z
    · rw [abs_of_nonpos h] at h₂
      simpa only [tent,sub_neg_eq_add,← sub_eq_add_neg,add_comm (relu (z-w))] using h₂
  have ha : 0 ≤ relu z := le_max_left _ _
  have hb := mul_nonneg ha ht
  have hc := mul_le_mul_of_nonneg_left h₁ hx
  unfold tent at hb hc ⊢
  unfold cost
  nlinarith only [hb,hc,sq_nonneg (relu (z+w) - relu z),sq_nonneg (relu (z-w) - relu z)]

theorem shift (x z ε : ℝ) (hx : 0 ≤ x) (he : 0 ≤ ε) :
    -2*x*ε ≤ cost x (z+ε) - cost x z := by
  have hl : relu z ≤ relu (z+ε) := max_le_max le_rfl (le_add_of_nonneg_right he)
  have hu : relu (z+ε) ≤ relu z + ε :=
    max_le (add_nonneg (le_max_left _ _) he) (add_le_add_left (le_max_right _ _) _)
  have hr : 0 ≤ relu z := le_max_left _ _
  unfold cost
  nlinarith only [mul_le_mul_of_nonneg_left hu hx, pow_le_pow_left₀ hr hl 2]

#print axioms midpoint
#print axioms shift

theorem tail_bound (u v : ℝ) :
    (u^2+v^2)/256 ≤ ∫ x in (1/2:ℝ)..1, (u*x+v)^2 := by
  rw [show (fun x : ℝ => (u*x+v)^2) =
    (fun x : ℝ => u^2*x^2 + (2*u*v)*x + v^2) by funext x; ring]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_id, intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  norm_num
  nlinarith only [sq_nonneg (v+3*u/4),sq_nonneg (v+3*u/2),sq_nonneg u]

#print axioms tail_bound

end
end MAIS.AlignmentFrontier.Tied.Pair
