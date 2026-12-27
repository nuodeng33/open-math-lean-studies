import SevenActualSuccessMass
import Mathlib.MeasureTheory.Measure.Prod
open Set MeasureTheory
open scoped ENNReal BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 3000000

private theorem prefixLaw_finite (a:Option ℕ) (i:ℕ) :
    IsFiniteMeasure (descPrefixLaw (descMixedLaw a) i) := by
  induction i with
  | zero =>
    change IsFiniteMeasure (Measure.dirac (PUnit.unit : DescPrefix 0))
    infer_instance
  | succ i ih =>
    change IsFiniteMeasure ((descPrefixLaw (descMixedLaw a) i).prod (descMixedLaw a i))
    let _ := ih
    infer_instance

/-- The genuine translated shift is jointly measurable, including all
continuous parameters rather than merely each separate fixed section. -/
theorem actualPrefixShift_joint_measurable (i:ℕ) :
    Measurable (fun p : (ℝ×ℝ×ℝ) × DescPrefix i =>
      actualPrefixShift p.1.1 p.1.2.1 p.1.2.2 i p.2) := by
  unfold actualPrefixShift
  split
  · rename_i hi
    unfold sevenActualShift sevenTranslatedShift
    apply Measurable.add (Measurable.sub _ _) _
    · change Measurable (fun p : (ℝ×ℝ×ℝ) × DescPrefix i =>
        ∑ l∈sevenHigherRows (D slots[i]) (slots[i]/2),
           descY i p.2 (2*l+slots[i]%2)*(Nat.choose l (slots[i]/2):ℝ)*(-p.1.1)^(l-slots[i]/2))
      apply Finset.measurable_sum
      intro l _
      exact (((descY_measurable i _).comp measurable_snd).mul_const _).mul
        ((measurable_fst.comp measurable_fst).neg.pow_const _)
    · change Measurable (fun p : (ℝ×ℝ×ℝ) × DescPrefix i =>
        (if slots[i]%2=0 then 1 else p.1.2.1)*((D slots[i]+1-slots[i]/2:ℕ):ℝ)*
          (Nat.choose (D slots[i]+2) (slots[i]/2):ℝ)*(-p.1.1)^(D slots[i]+2-slots[i]/2))
      have hα : Measurable (fun p : (ℝ×ℝ×ℝ) × DescPrefix i =>
          if slots[i]%2=0 then (1:ℝ) else p.1.2.1) := by
        by_cases hp : slots[i]%2=0
        · simp only [hp,ite_true]; exact measurable_const
        · simp only [hp,ite_false]; fun_prop
      exact ((hα.mul_const _).mul_const _).mul ((measurable_fst.comp measurable_fst).neg.pow_const _)
    · change Measurable (fun p : (ℝ×ℝ×ℝ) × DescPrefix i =>
        (if slots[i]%2=0 then 0 else p.1.2.2)*
          (Nat.choose (D slots[i]+1) (slots[i]/2):ℝ)*(-p.1.1)^(D slots[i]+1-slots[i]/2))
      have hδ : Measurable (fun p : (ℝ×ℝ×ℝ) × DescPrefix i =>
          if slots[i]%2=0 then (0:ℝ) else p.1.2.2) := by
        by_cases hp : slots[i]%2=0
        · simp only [hp,ite_true]; exact measurable_const
        · simp only [hp,ite_false]; fun_prop
      exact (hδ.mul_const _).mul ((measurable_fst.comp measurable_fst).neg.pow_const _)
  · exact measurable_const

/-- A finite original descending success event is jointly measurable in
c, gamma, Delta and all sampled coordinates. -/
theorem actualPrefixGood_joint_measurable (n k i:ℕ) :
    MeasurableSet {p : (ℝ×ℝ×ℝ) × DescPrefix i |
      p.2 ∈ descPrefixGood (actualPrefixShift p.1.1 p.1.2.1 p.1.2.2)
        (roundedPrefixRadius n k) i} := by
  induction i with
  | zero => simp [descPrefixGood]
  | succ i ih =>
    change MeasurableSet {p : (ℝ×ℝ×ℝ) × (DescPrefix i × ℝ) |
      p.2.1 ∈ descPrefixGood (actualPrefixShift p.1.1 p.1.2.1 p.1.2.2)
        (roundedPrefixRadius n k) i ∧
      |p.2.2 + actualPrefixShift p.1.1 p.1.2.1 p.1.2.2 i p.2.1| ≤ roundedPrefixRadius n k i}
    have hm : Measurable (fun p : (ℝ×ℝ×ℝ) × (DescPrefix i × ℝ) => (p.1,p.2.1)) :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    have hs := (actualPrefixShift_joint_measurable i).comp hm
    exact (hm ih).inter (measurableSet_le (continuous_abs.measurable.comp
      ((measurable_snd.comp measurable_snd).add hs)) measurable_const)

/-- The actual success probability is measurable in the continuous
parameters and so may be integrated using the published parameter laws. -/
theorem actualSuccessMass_measurable (n k:ℕ) (a:Option ℕ) :
    Measurable (fun p : ℝ×ℝ×ℝ => actualSuccessMass n k p.1 p.2.1 p.2.2 a) := by
  unfold actualSuccessMass
  let _ := prefixLaw_finite a 36
  have h := measurable_measure_prodMk_left
    (ν:=descPrefixLaw (descMixedLaw a) 36)
    (actualPrefixGood_joint_measurable n k 36)
  exact h.ennreal_toReal

#print axioms actualPrefixShift_joint_measurable
#print axioms actualPrefixGood_joint_measurable
#print axioms actualSuccessMass_measurable
end
end ChapterSixVolume
