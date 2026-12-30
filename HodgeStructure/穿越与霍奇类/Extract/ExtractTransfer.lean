import ExtractFinish

open Module
open scoped Classical
noncomputable section
namespace Extract

variable {K T V : Type*} [Field K] [AddCommGroup T] [Module K T]
  [AddCommGroup V] [Module K V]

variable {E : Type*} [AddCommGroup E] [Module K E]

/-- Each evaluated homogeneous coefficient is read through a one-slot output. -/
theorem transport {a : T →ₗ[K] E} {x : E} {y : V} {d : ℕ}
    (f : E →ₗ[K] V) (im : f x = y)
    (c : Fin d → Dual K E → K) (z : Dual K V → Fin d → T)
    (eq : ∀ l : Dual K E, (l x)^d + ∑ i, c i l * (l x)^(d-1-i.val) = 0)
    (law : ∀ (w : Dual K V) i, w (f (a (z w i))) = c i (w.comp f)) :
    formula (f.comp a) y d z := by
  intro w
  have h := eq (w.comp f)
  simp only [LinearMap.comp_apply,im] at h
  simpa only [LinearMap.comp_apply,law] using h

end Extract
end
