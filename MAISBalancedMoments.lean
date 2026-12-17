module

public import MAISBalancedRoot

@[expose] public section

/-! Exactly integrate the clipped moments on both axes and the unit square.
No restriction on the offset is used in the integration. -/
open MeasureTheory Set Filter
open scoped Interval Topology
namespace MAIS.AlignmentFrontier.Tied.Pair
noncomputable section

theorem drelu_pow (k : ℕ) (x : ℝ) :
    HasDerivAt (fun y => relu y ^ (k+2)) (((k:ℝ)+2)*relu x^(k+1)) x := by
  have ht (z : ℝ) : HasDerivAt (fun y => y^(k+2)) (((k:ℝ)+2)*z^(k+1)) z := by
    simpa using (hasDerivAt_id' z).fun_pow (k+2)
  rcases lt_trichotomy x 0 with h | rfl | h
  · simp only [relu,max_eq_left h.le, pow_succ,mul_zero]
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with y hy
    simp [max_eq_left (le_of_lt hy)]
  · simp only [relu,max_self, pow_succ,mul_zero]
    have hl : HasDerivWithinAt (fun y : ℝ => relu y ^ (k+2)) 0 (Iic 0) 0 := by
      apply (hasDerivAt_const (0:ℝ) (0:ℝ)).hasDerivWithinAt.congr_of_mem _ (show (0:ℝ) ∈ Iic 0 by simp)
      intro y hy
      simp [relu,max_eq_left (mem_Iic.mp hy)]
    have hr : HasDerivWithinAt (fun y : ℝ => relu y ^ (k+2)) 0 (Ici 0) 0 := by
      have h₀ : HasDerivAt (fun y : ℝ => y^(k+2)) 0 0 := by simpa using ht 0
      apply h₀.hasDerivWithinAt.congr_of_mem _ (show (0:ℝ) ∈ Ici 0 by simp)
      intro y hy
      simp [relu,max_eq_right (mem_Ici.mp hy)]
    have he := hl.union hr
    rw [Iic_union_Ici,hasDerivWithinAt_univ] at he
    exact he
  · rw [show relu x = x from max_eq_right h.le]
    apply (ht x).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with y hy
    rw [relu,max_eq_right (le_of_lt hy)]

theorem dx2 (a x : ℝ) : HasDerivAt (fun y => relu (y+a)^2) (2*relu (x+a)) x := by
  convert (drelu_pow 0 (x+a)).comp x ((hasDerivAt_id' x).add_const a) using 1 <;> norm_num [Function.comp_def]
theorem dx3 (a x : ℝ) : HasDerivAt (fun y => relu (y+a)^3) (3*relu (x+a)^2) x := by
  convert (drelu_pow 1 (x+a)).comp x ((hasDerivAt_id' x).add_const a) using 1 <;> norm_num [Function.comp_def]
theorem dx4 (a x : ℝ) : HasDerivAt (fun y => relu (y+a)^4) (4*relu (x+a)^3) x := by
  convert (drelu_pow 2 (x+a)).comp x ((hasDerivAt_id' x).add_const a) using 1 <;> norm_num [Function.comp_def]

theorem intX2 (a : ℝ) : (∫ x in (0:ℝ)..1, relu (x+a)^2) =
    (relu (1+a)^3 - relu a^3)/3 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => relu (x+a)^3/3) _ (by apply Continuous.intervalIntegrable; unfold relu; fun_prop)]
  · rw [zero_add]; ring
  · intro x _
    convert (dx3 a x).div_const 3 using 1
    ring

theorem intX3 (a : ℝ) : (∫ x in (0:ℝ)..1, relu (x+a)^3) =
    (relu (1+a)^4 - relu a^4)/4 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => relu (x+a)^4/4) _ (by apply Continuous.intervalIntegrable; unfold relu; fun_prop)]
  · rw [zero_add]; ring
  · intro x _
    convert (dx4 a x).div_const 4 using 1
    ring

theorem intW1 (a : ℝ) : (∫ x in (0:ℝ)..1, x * relu (x+a)) =
    relu (1+a)^2/2 - (relu (1+a)^3 - relu a^3)/6 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => x*relu (x+a)^2/2-relu (x+a)^3/6) _
    (by apply Continuous.intervalIntegrable; unfold relu; fun_prop)]
  · rw [zero_add]; ring
  · intro x _
    convert (((hasDerivAt_id' x).mul (dx2 a x)).div_const 2).sub
      ((dx3 a x).div_const 6) using 1
    ring

theorem intW2 (a : ℝ) : (∫ x in (0:ℝ)..1, x * relu (x+a)^2) =
    relu (1+a)^3/3 - (relu (1+a)^4 - relu a^4)/12 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => x*relu (x+a)^3/3-relu (x+a)^4/12) _
    (by apply Continuous.intervalIntegrable; unfold relu; fun_prop)]
  · rw [zero_add]; ring
  · intro x _
    convert (((hasDerivAt_id' x).mul (dx3 a x)).div_const 3).sub
      ((dx4 a x).div_const 12) using 1
    ring

theorem intY1 (a : ℝ) : (∫ y in (0:ℝ)..1, relu (a-y)) =
    (relu a^2 - relu (a-1)^2)/2 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun y => relu (a-y)^2/(-2)) _ (by apply Continuous.intervalIntegrable; unfold relu; fun_prop)]
  · rw [sub_zero]; ring
  · intro y _
    convert ((drelu_pow 0 (a-y)).comp y ((hasDerivAt_id' y).const_sub a)).div_const (-2) using 1 <;> norm_num [Function.comp_def]

theorem intY2 (a : ℝ) : (∫ y in (0:ℝ)..1, relu (a-y)^2) =
    (relu a^3 - relu (a-1)^3)/3 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun y => relu (a-y)^3/(-3)) _ (by apply Continuous.intervalIntegrable; unfold relu; fun_prop)]
  · rw [sub_zero]; ring
  · intro y _
    convert ((drelu_pow 1 (a-y)).comp y ((hasDerivAt_id' y).const_sub a)).div_const (-3) using 1 <;> norm_num [Function.comp_def]

/-- The two raw moments of the ReLU input at any offset. -/
def HC (s a : ℝ) : ℝ := pairExpectation s (fun x y => x*relu (x+a-y))
def HH (s a : ℝ) : ℝ := pairExpectation s (fun x y => relu (x+a-y)^2)

theorem HC_eq (s a : ℝ) : HC s a =
    s*(1-s)*(relu (1+a)^2/2 - (relu (1+a)^3 - relu a^3)/6) +
    (1-s)^2*((relu (1+a)^3 - relu a^3)/6 -
      (relu (1+a)^4 - 2*relu a^4 + relu (a-1)^4)/24) := by
  unfold HC pairExpectation
  simp only [zero_mul, sub_zero,intervalIntegral.integral_zero,
    intervalIntegral.integral_const_mul, intY1,
    show ∀ x, x+a-1=x+(a-1) from fun x => by ring]
  simp_rw [← mul_div_assoc, mul_sub]
  rw [intervalIntegral.integral_div,intervalIntegral.integral_sub
      (by apply Continuous.intervalIntegrable; unfold relu; fun_prop)
      (by apply Continuous.intervalIntegrable; unfold relu; fun_prop),
    intW2, intW2, intW1, show 1+(a-1) = a by ring]
  ring

theorem HH_eq (s a : ℝ) : HH s a =
    s^2*relu a^2 + s*(1-s)*(relu (1+a)^3 - relu (a-1)^3)/3 +
    (1-s)^2*(relu (1+a)^4 - 2*relu a^4 + relu (a-1)^4)/12 := by
  unfold HH pairExpectation
  simp only [zero_add,sub_zero,intY2,show ∀ x, x+a-1=x+(a-1) from fun x => by ring]
  rw [intervalIntegral.integral_div,intervalIntegral.integral_sub
      (by apply Continuous.intervalIntegrable; unfold relu; fun_prop)
      (by apply Continuous.intervalIntegrable; unfold relu; fun_prop),
    intX3, intX3, intX2, show 1+(a-1) = a by ring]
  ring

theorem moments (s : ℝ) {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) :
    HC s a = C s a ∧ HH s a = H s a := by
  rw [HC_eq,HH_eq]
  simp only [relu,max_eq_right ha.1,max_eq_right (add_nonneg zero_le_one ha.1),
    max_eq_left (sub_nonpos.mpr ha.2)]
  unfold C H variance
  constructor <;> ring

#print axioms HC_eq
#print axioms HH_eq
#print axioms moments

end
end MAIS.AlignmentFrontier.Tied.Pair
