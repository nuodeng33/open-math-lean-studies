import KSFullVeilTensor

namespace KSVeil
open KSSeed KSOuter Finset
open scoped Matrix Manifold ContDiff
noncomputable section

def layer (s t : Vertex) : Atlas.Multiplier Atlas.Eight where
  value a x := ∏ i, Complex.exp (exponent s t a x i)
  nonzero _ _ := prod_ne_zero_iff.mpr fun i _ => Complex.exp_ne_zero _
  zero x := by simp only [jointZero,prod_const_one]
  product a c x := by simp only [atJoint,prod_mul_distrib]
  entire a := contDiff_prod fun i _ => jointCont _ _ a i

def full (s t : Vertex) : Atlas.Multiplier Atlas.Eight where
  value a x := multiplier.value a x/(layer s t).value a x
  nonzero a x := div_ne_zero (multiplier.nonzero _ _) ((layer s t).nonzero _ _)
  zero x := by rw [multiplier.zero,(layer s t).zero,div_one]
  product a c x := by rw [multiplier.product,(layer s t).product];ring
  entire a := (multiplier.entire a).div ((layer s t).entire a) ((layer s t).nonzero a)

theorem ambientFormula (s t : Vertex) (a : Net) (x : Whole) :
    Atlas.total (KSHeight.factors s t 0) (full s t) a x =
      multiplier.value a x • tensorRows s t a x := by
  have q : (full s t).value a x * (layer s t).value a x = multiplier.value a x :=
    div_mul_cancel₀ _ ((layer s t).nonzero _ _)
  rw [Atlas.total,allSlots,smul_smul]
  exact congrArg (fun c => c • tensorRows s t a x) q

theorem coincides (s t : Vertex) (w x : Whole) (a : Net)
    (p : (pair s t).admissible a) (h : (pair s t).onSupport w x) :
    (full s t).value a x = (twist s t w).value a x :=
  (div_eq_iff ((layer s t).nonzero a x)).mpr (optical s t w x a p h).symm

theorem sameCharts (s t : Vertex) (w x : Whole) (a : Net)
    (p : (pair s t).admissible a) (h : (pair s t).onSupport w x) :
    Atlas.total (KSHeight.factors s t 0) (full s t) a x =
      Atlas.total (KSHeight.factors s t 0) (twist s t w) a x := by
  rw [ambientFormula,chartEquality s t w x a p h]

open KSHeight

theorem onGrid (s t : Vertex) (c : Atlas.Eight → ℤ) (p : fixed (pair s t) c)
    (a : Period) : (pair s t).admissible (raise c a) := by
  intro i h
  change KSOuter.act ((pair s t).chart.rows i) (raise c a) = 0
  rw [Data.atEntry,p i h,zero_smul]

theorem rayDegree (s t : Vertex) (w : Whole) (c : Atlas.Eight → ℤ)
    (p : fixed (pair s t) c) :
    test (induced (full s t) w c) = 0 := by
  have e : induced (full s t) w c = induced (twist s t w) w c := by
    have v : ∀ a x, (induced (full s t) w c).F a x = (induced (twist s t w) w c).F a x :=
      fun a x => coincides s t w _ _ (onGrid s t c p a) (along _ c p w x)
    have u := funext fun a => funext (v a)
    generalize induced (full s t) w c = A at u ⊢
    generalize induced (twist s t w) w c = B at u ⊢
    cases A
    cases B
    simp only at u
    cases u
    rfl
  rw [e,zeroDegree s t w]

end
end KSVeil