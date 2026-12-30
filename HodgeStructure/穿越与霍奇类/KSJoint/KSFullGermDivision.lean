import KSFullGermIntegral

namespace KSGerm
open Filter Topology
open scoped ContDiff
noncomputable section

open Set MeasureTheory

theorem derivative (i : I) (f : V → ℂ) (x : V) (t : ℝ) (h : goodAt f (stretch i x t)) :
    HasDerivAt (f ∘ stretch i x) (x i * along i f x t) t := by
  have k := (h.2.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (derivativePath i x t)
  rw [complexLinear f _ h.2,smul_eq_mul] at k
  exact k

theorem exactAt (i : I) (f : V → ℂ) (x : V) (h : safe i f x) :
    x i * integral i f x = f x - f (clip i x) := by
  have a : ContinuousOn (fun t => x i * along i f x t) (uIcc 0 1) := by
    intro t ht
    have u := (smoothAt i f x t (h t ht)).continuousAt
    exact (continuousAt_const.mul
      (u.comp (continuousAt_const.prodMk continuousAt_id))).continuousWithinAt
  have q := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => derivative i f x t (h t ht)) a.intervalIntegrable
  rwa [intervalIntegral.integral_const_mul,Function.comp_apply,Function.comp_apply,finish,start]
    at q

theorem divide (i : I) {f : V → ℂ} (h : good f) :
    good (integral i f) ∧ ∀ᶠ x in 𝓝 0, x i * integral i f x = f x - f (clip i x) := by
  have k := (small i h).mono (fun x hx => exactAt i f x hx)
  exact ⟨regular i (sub h (comp h (clip i))) (smoothIntegral i h) k,k⟩

end
end KSGerm