import SevenPrefixSupport
open Set MeasureTheory
open scoped ENNReal
namespace ChapterSixVolume
noncomputable section

private theorem unitLaw_cube : unitLaw (Icc (-1:ℝ) 1)=1 := by
  rw [unitLaw,smul_apply,Measure.restrict_apply measurableSet_Icc,inter_self,Real.volume_Icc]
  norm_num [smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

private theorem signLaw_univ : signLaw univ=1 := by
  unfold signLaw
  rw [smul_apply,add_apply,smul_eq_mul,Measure.dirac_apply_of_mem (mem_univ _),Measure.dirac_apply_of_mem (mem_univ _)]
  rw [show (1+1:ℝ≥0∞)=2 by norm_num,one_div]
  exact ENNReal.inv_mul_cancel (by norm_num : (2:ℝ≥0∞)≠0) (by simp : (2:ℝ≥0∞)≠⊤)

private theorem signLaw_cube : signLaw (Icc (-1:ℝ) 1)=1 := by
  unfold signLaw
  rw [smul_apply,add_apply,smul_eq_mul,Measure.dirac_apply_of_mem (by norm_num : (1:ℝ)∈Icc (-1:ℝ) 1),
    Measure.dirac_apply_of_mem (by norm_num : (-1:ℝ)∈Icc (-1:ℝ) 1)]
  rw [show (1+1:ℝ≥0∞)=2 by norm_num,one_div]
  exact ENNReal.inv_mul_cancel (by norm_num : (2:ℝ≥0∞)≠0) (by simp : (2:ℝ≥0∞)≠⊤)

/-- An ordinary sample uses the original uniform law; exactly one
specified anchor (if any) uses the fair sign law. -/
def descMixedLaw (anchor : Option ℕ) (n:ℕ) : Measure ℝ :=
  if anchor=some n then signLaw else unitLaw

instance mixedLawFinite (anchor : Option ℕ) (n:ℕ) : IsFiniteMeasure (descMixedLaw anchor n) := by
  constructor
  unfold descMixedLaw
  split
  · rw [signLaw_univ]; simp
  · rw [unitLaw_univ]; simp

def descMixedFactor (anchor : Option ℕ) (r s : ℕ→ℝ) (n:ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (if anchor=some n then anchorLower (r n) (s n) else sectionLower (r n) (s n))

/-- Actual probability bound for the ordinary/single-anchor descending
conditional tests. The shift bound is only needed on the supported
previous coefficients, which all lie in the original unit cube. -/
theorem descMixed_lower (anchor : Option ℕ)
    (δ : (n:ℕ)→DescPrefix n→ℝ) (r s:ℕ→ℝ)
    (hδ : ∀ n, Measurable (δ n)) (hr : ∀ n, 0≤r n)
    (hs : ∀ n x, x∈descPrefixSupport n → |δ n x|≤s n) (n:ℕ) :
    descProduct (descMixedFactor anchor r s) n ≤
      descPrefixLaw (descMixedLaw anchor) n (descPrefixGood δ r n) := by
  apply descPrefix_lower_on_support
  · exact hδ
  · intro l
    unfold descMixedLaw
    split
    · exact signLaw_univ
    · exact unitLaw_univ
  · intro l
    unfold descMixedLaw
    split
    · exact signLaw_cube
    · exact unitLaw_cube
  · intro l x hx
    unfold descMixedFactor descMixedLaw
    by_cases ha : anchor=some l
    · simp only [ha,ite_true]
      exact anchorLower_bound (hs l x hx)
    · simp only [ha,ite_false]
      exact unitLaw_test_lower (hr l) (hs l x hx)

#print axioms descMixed_lower
end
end ChapterSixVolume
