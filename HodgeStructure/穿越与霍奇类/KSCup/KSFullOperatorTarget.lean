import KSFullOperatorSource

namespace KSOperator
open KSKoszul KSUnary
open scoped Matrix Manifold ContDiff
noncomputable section

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
variable {N : Type} [AddCommGroup N] [Module R N]

def finalRight (x : Box (M →ₗ[R] N)) (y : ℕ → Box (N →ₗ[R] R)) :=
  ∑ p : Fin 3, (adjoin (parity (y p))).comp (intoOne (sheet p x))

set_option maxHeartbeats 850000 in
theorem finalRightFormula (x : Box (M →ₗ[R] N)) (y : ℕ → Box (N →ₗ[R] R)) :
    finalRight x y = targetMap (invert (weave (fun a b => LinearMap.comp b a) x y)) := by
  apply LinearMap.ext
  intro v
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [finalRight,Fin.sum_univ_three,adjoin,intoOne,targetMap,parity,sheet,
      weave,invert,twist,horizontal]

def final (x : Box (M →ₗ[R] N)) (y : ℕ → Box (N →ₗ[R] R)) :=
  ∑ p : Fin 3, (addBack (parity (y p))).comp (intoOne (sheet p x))

theorem postcomp (x : Box (M →ₗ[R] N)) (y : ℕ → Box (N →ₗ[R] R)) :
    final x y = swapped.comp (finalRight x y) := by
  apply LinearMap.ext
  intro v
  simp [finalRight,final,Fin.sum_univ_three,addBack]

theorem switchTarget (X : Both (M →ₗ[R] R)) :
    swapped.comp (targetMap X) = targetMap (invert X) := by
  apply LinearMap.ext
  intro v
  funext i j
  change twist i j (X j i v) = (twist i j (X j i)) v
  unfold twist
  split <;> rfl

theorem finalFormula (x : Box (M →ₗ[R] N)) (y : ℕ → Box (N →ₗ[R] R)) :
    final x y = targetMap (weave (fun a b => LinearMap.comp b a) x y) := by
  rw [postcomp,finalRightFormula,switchTarget,twice]

end
end KSOperator