import KSFullOperatorMiddle

namespace KSOperator
open KSKoszul KSUnary
open scoped Matrix Manifold ContDiff
noncomputable section

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
variable {N : Type} [AddCommGroup N] [Module R N]

def initial (x : Box M) (y : ℕ → Box (M →ₗ[R] N)) :=
  ∑ p : Fin 3, (fromOne (parity (y p))).comp (remove (sheet p x))

set_option maxHeartbeats 1400000 in
theorem initialFormula (x : Box M) (y : ℕ → Box (M →ₗ[R] N)) :
    initial x y = sourceMap (R:=R) (weave (fun a (b : M →ₗ[R] N) => b a) x y) := by
  apply LinearMap.ext
  intro v
  simp [initial,Fin.sum_univ_three,fromOne,remove,testRow,Fin.sum_univ_four,sheet,
    sourceMap,action,unwhole,uninner,restore,weave,revertRow,twist,parity,horizontal]
  abel

def initialRight (x : Box M) (y : ℕ → Box (M →ₗ[R] N)) :=
  ∑ p : Fin 3, (fromOne (parity (y p))).comp (remain (sheet p x))

theorem precomp (x : Box M) (y : ℕ → Box (M →ₗ[R] N)) :
    initialRight x y = (initial x y).comp swapped := by
  apply LinearMap.ext
  intro v
  simp [initialRight,initial,Fin.sum_univ_three,remain]

set_option maxHeartbeats 1400000 in
theorem switchSource (X : Both N) :
    (sourceMap (R:=R) X).comp swapped = sourceMap (invert X) := by
  apply LinearMap.ext
  intro v
  simp [swapped,invert,Fin.sum_univ_four,sourceMap,action,testRow,unwhole,uninner,
    restore,revertRow,twist,horizontal,parity]
  abel

theorem initialRightFormula (x : Box M) (y : ℕ → Box (M →ₗ[R] N)) :
    initialRight x y =
      sourceMap (R:=R) (invert (weave (fun a (b : M →ₗ[R] N) => b a) x y)) := by
  rw [precomp,initialFormula,switchSource]

end
end KSOperator