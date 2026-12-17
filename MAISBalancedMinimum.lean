module

public import MAISBalancedGain

@[expose] public section

/-! Lemma 7: minimize the original balanced two-output tied loss with independent biases. -/
open Set MeasureTheory
namespace MAIS.AlignmentFrontier.Tied.Pair
noncomputable section
variable {s a t : ℝ}

def rowErr (t b x y : ℝ) : ℝ := (x-relu (t*(x-y)+b))^2
def row (s t b : ℝ) : ℝ := pairExpectation s (rowErr t b)
def balanced (s t b₁ b₂ : ℝ) : ℝ :=
  pairExpectation s (tiedLoss (Real.sqrt t) (-Real.sqrt t) b₁ b₂)

theorem pair_two (hs : 0 < s) (hs' : s < 1) (i j : Fin 2) (hij : i ≠ j)
    (f : ℝ → ℝ → ℝ) (hf : Continuous (Function.uncurry f)) :
    pairExpectation s f = ∫ x, f (x i) (x j) ∂inputLaw 2 s := by
  rw [integral_pair_eval hs.le hs'.le i j hij hf, integral_pair_mixture hs.le hs'.le hf]

theorem row_two (hs : 0 < s) (hs' : s < 1) (t b : ℝ) (i j : Fin 2) (hij : i ≠ j) :
    row s t b = ∫ x, rowErr t b (x i) (x j) ∂inputLaw 2 s := by
  apply pair_two hs hs' i j hij
  unfold Function.uncurry rowErr relu
  fun_prop

theorem balanced_rows (hs : 0 < s) (hs' : s < 1) (ht : 0 ≤ t) (b₁ b₂ : ℝ) :
    balanced s t b₁ b₂ = row s t b₁ + row s t b₂ := by
  have hf : Continuous (Function.uncurry (tiedLoss (Real.sqrt t) (-Real.sqrt t) b₁ b₂)) := by
    unfold Function.uncurry tiedLoss relu
    fun_prop
  unfold balanced
  rw [pair_two hs hs' 0 1 (by decide) _ hf, row_two hs hs' _ _ 0 1 (by decide),
      row_two hs hs' _ _ 1 0 (by decide), ← integral_add
        (input_integrable hs.le hs'.le (by unfold rowErr relu; fun_prop))
        (input_integrable hs.le hs'.le (by unfold rowErr relu; fun_prop))]
  apply integral_congr_ae
  filter_upwards with x
  have hw := Real.sq_sqrt ht
  have h₁ : Real.sqrt t * (Real.sqrt t*x 0 + -Real.sqrt t*x 1) = t*(x 0-x 1) := by
    linear_combination (x 0-x 1) * hw
  have h₂ : -Real.sqrt t * (Real.sqrt t*x 0 + -Real.sqrt t*x 1) = t*(x 1-x 0) := by
    linear_combination (x 1-x 0) * hw
  simp only [tiedLoss,h₁,h₂,rowErr]

theorem row_zero (hs : 0 < s) (hs' : s < 1) (b : ℝ) :
    row s 0 b = variance s + (relu b - (1-s)/2)^2 := by
  rw [row_two hs hs' _ _ 0 1 (by decide)]
  simp only [rowErr,zero_mul,zero_add]
  rw [marginal_integral hs.le hs'.le 0 (f := fun x => (x-relu b)^2) (by fun_prop),
    integral_constant_prediction hs.le hs'.le]

theorem row_eval (hs : 0 < s) (hs' : s < 1) (ht : 0 ≤ t) (b : ℝ) :
    row s t (t*b) = (1-s)/3-2*t*HC s b+t^2*HH s b := by
  have he : ∀ x y, rowErr t (t*b) x y =
      x^2 - 2*t*(x*relu (x+b-y)) + t^2*relu (x+b-y)^2 := by
    intro x y
    have hm : relu (t*(x-y)+t*b) = t*relu (x+b-y) := by
      unfold relu
      rw [show t*(x-y)+t*b=t*(x+b-y) by ring, mul_max_of_nonneg _ _ ht, mul_zero]
    rw [rowErr,hm]
    ring
  have hf : Continuous (Function.uncurry (fun x y => x*relu (x+b-y))) := by
    unfold Function.uncurry relu
    fun_prop
  have hg : Continuous (Function.uncurry (fun x y => relu (x+b-y)^2)) := by
    unfold Function.uncurry relu
    fun_prop
  have hv : (∫ x, x 0 ^ 2 ∂inputLaw 2 s) = (1-s)/3 := by
    rw [marginal_integral hs.le hs'.le 0 (f := fun x => x^2) (by fun_prop)]
    have h := integral_constant_prediction hs.le hs'.le 0
    simp only [sub_zero] at h
    rw [h]
    unfold variance
    ring
  unfold HC HH
  rw [row_two hs hs' _ _ 0 1 (by decide),pair_two hs hs' 0 1 (by decide) _ hf,
      pair_two hs hs' 0 1 (by decide) _ hg]
  simp_rw [he]
  rw [integral_add (input_integrable hs.le hs'.le (by unfold relu; fun_prop))
        (input_integrable hs.le hs'.le (by unfold relu; fun_prop)),
      integral_sub (input_integrable hs.le hs'.le (by fun_prop))
        (input_integrable hs.le hs'.le (by unfold relu; fun_prop)),
      integral_const_mul, integral_const_mul,hv]

def scale (s a : ℝ) : ℝ := C s a / H s a
def floorRisk (s a : ℝ) : ℝ := (1-s)/3 - gain s a
def B₂ (s a : ℝ) : ℝ := ((2 : ℕ) : ℝ) *(1-s)/((3 : ℕ) : ℝ) - ((2 : ℕ) : ℝ) * C s a ^ 2 / H s a

theorem square (t u v : ℝ) (hv : 0 < v) :
    -2*t*u+t^2*v = -u^2/v + v*(t-u/v)^2 := by
  field_simp
  ring

theorem row_opt (hs : 0 < s) (hs' : s < 1) (ha : a ∈ Ioo (0:ℝ) 1)
    (hk : K s a = 0) (ht : 0 ≤ t) (b : ℝ) :
    floorRisk s a ≤ row s t b ∧
    (row s t b = floorRisk s a ↔ t = scale s a ∧ b = t*a) := by
  have hac := Ioo_subset_Icc_self ha
  have hH := H_pos hs hs' hac
  have hp : 0 < scale s a := div_pos (C_pos hs hs' hac) hH
  have htriv : floorRisk s a < variance s := by
    have h := (constant_gain hs hs').trans
      (max_gain hs hs' ha hk (right_mem_Icc.mpr zero_le_one) ha.2.ne')
    unfold floorRisk
    unfold variance
    linarith
  rcases ht.eq_or_lt with ht' | ht'
  · subst t
    rw [row_zero hs hs']
    have hlt := htriv.trans_le (le_add_of_nonneg_right (sq_nonneg (relu b - (1-s)/2)))
    exact ⟨hlt.le,iff_of_false hlt.ne' (fun h => hp.ne h.1)⟩
  let d := b/t
  have hd : t*d = b := mul_div_cancel₀ b ht'.ne'
  have hd' : d = a ↔ b = t*a := by
    rw [← hd]
    exact (mul_right_inj' ht'.ne').symm
  have he := row_eval hs hs' ht d
  rw [hd] at he
  by_cases h : d = a
  · have hb := hd'.mp h
    rw [h,(moments s hac).1,(moments s hac).2,sub_eq_add_neg,← neg_mul,← neg_mul,
        add_assoc, square t (C s a) (H s a) hH, ← add_assoc,neg_div,← sub_eq_add_neg] at he
    change row s t b = floorRisk s a + H s a * (t-scale s a)^2 at he
    rw [he]
    constructor
    · exact le_add_of_nonneg_right (mul_nonneg hH.le (sq_nonneg _))
    · rw [add_eq_left, mul_eq_zero, or_iff_right hH.ne', sq_eq_zero_iff, sub_eq_zero]
      exact ⟨fun ht => ⟨ht,hb⟩,And.left⟩
  have hlt : floorRisk s a < row s t b := by
    rw [he]
    rcases le_or_gt d (-1) with h₀|h₀
    · rw [(left_zero s h₀).1,(left_zero s h₀).2,mul_zero,mul_zero,sub_zero,add_zero]
      unfold variance at htriv
      nlinarith [sq_nonneg (1-s)]
    · obtain ⟨hdp,hg⟩ := strict_gain hs hs' ha hk h₀ h
      have hsq := square t (HC s d) (HH s d) hdp
      rw [neg_div] at hsq
      unfold floorRisk
      linarith [mul_nonneg hdp.le (sq_nonneg (t - HC s d / HH s d))]
  exact ⟨hlt.le,iff_of_false hlt.ne' (fun heq => h (hd'.mpr heq.2))⟩

/-- The stated minimum and equality conditions for every nonnegative scale and
arbitrary independent output biases. -/
theorem balanced_opt (hs : 0 < s) (hs' : s < 1) (ha : a ∈ Ioo (0:ℝ) 1)
    (hk : K s a = 0) (ht : 0 ≤ t) (b₁ b₂ : ℝ) :
    B₂ s a ≤ balanced s t b₁ b₂ ∧
    (balanced s t b₁ b₂ = B₂ s a ↔ t = scale s a ∧ b₁ = t*a ∧ b₂ = t*a) := by
  have h : B₂ s a = floorRisk s a + floorRisk s a := by
    unfold B₂ floorRisk gain
    ring
  rw [h, balanced_rows hs hs' ht]
  obtain ⟨hl,hel⟩ := row_opt hs hs' ha hk ht b₁
  obtain ⟨hr,her⟩ := row_opt hs hs' ha hk ht b₂
  refine ⟨add_le_add hl hr,?_⟩
  constructor
  · intro he
    have h₁ := hel.mp (by linarith)
    have h₂ := her.mp (by linarith)
    exact ⟨h₁.1,h₁.2,h₂.2⟩
  · rintro ⟨ht',h₁,h₂⟩
    rw [hel.mpr ⟨ht',h₁⟩, her.mpr ⟨ht',h₂⟩]

/-- Lemma 7. The root is unique on (0,1). At this root the exact value is attained,
and only the specified scale and pair of biases attain it. -/
theorem lemma7 (hs : 0 < s) (hs' : s < 1) :
    (∃! a, a ∈ Ioo (0:ℝ) 1 ∧ K s a = 0) ∧
    ∀ a ∈ Ioo (0:ℝ) 1, K s a = 0 →
      0 < scale s a ∧
      IsLeast {r | ∃ t b₁ b₂ : ℝ, 0 ≤ t ∧ balanced s t b₁ b₂ = r} (B₂ s a) ∧
      ∀ t : ℝ, 0 ≤ t → ∀ b₁ b₂, balanced s t b₁ b₂ = B₂ s a ↔
        t = scale s a ∧ b₁ = t*a ∧ b₂ = t*a := by
  refine ⟨unique_root hs hs',?_⟩
  intro a ha hk
  have hac := Ioo_subset_Icc_self ha
  have hp : 0 < scale s a := div_pos (C_pos hs hs' hac) (H_pos hs hs' hac)
  refine ⟨hp, ⟨?_,?_⟩, fun _ ht b₁ b₂ => (balanced_opt hs hs' ha hk ht b₁ b₂).2⟩
  · exact ⟨scale s a, scale s a*a, scale s a*a, hp.le,
      (balanced_opt hs hs' ha hk hp.le _ _).2.mpr ⟨rfl,rfl,rfl⟩⟩
  · rintro _ ⟨t,b₁,b₂,ht,rfl⟩
    exact (balanced_opt hs hs' ha hk ht b₁ b₂).1

#print axioms lemma7

end
end MAIS.AlignmentFrontier.Tied.Pair
