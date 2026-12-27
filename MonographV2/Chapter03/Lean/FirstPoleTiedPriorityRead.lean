import FirstPoleTiedGraded
import FirstPoleTiedFix

/-! Specialize a leading form to a short polynomial by its integral coefficients. -/
namespace MultiplicationBudget.BReflection.Balanced.Blowup
noncomputable section
set_option maxRecDepth 62000
set_option maxHeartbeats 8000000

open Sparse
variable {K : Type} [CommRing K]

theorem read_special (p : List Term) (w : Fin 11 → K) (f : Fix) (h : f.valid (vec 1 1 w))
    (e : evalTerms p w=0) {q : IP} (safe : smallDigits p=true)
    (same : f.result (table p)=q) : read (vec 1 1 w) q=0 := by
  rw [←same,Fix.result_value h,compact_value _ _ safe,e]

#print axioms read_special
end
end MultiplicationBudget.BReflection.Balanced.Blowup
