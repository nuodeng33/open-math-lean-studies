import KSFullOperatorSheets

namespace KSOperator
open KSKoszul KSUnary
open scoped Matrix Manifold ContDiff
noncomputable section

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
variable {N : Type} [AddCommGroup N] [Module R N]

variable {P : Type} [AddCommGroup P] [Module R P]

/-- Use the horizontal degree of the first operand to choose the
overlapping suffix of the second operand. -/
def middle (x : Box (M →ₗ[R] N)) (y : ℕ → Box (N →ₗ[R] P)) :=
  ∑ p : Fin 3, (intoOne (parity (y p))).comp (fromOne (sheet p x))

set_option maxHeartbeats 900000 in
theorem middleFormula (x : Box (M →ₗ[R] N)) (y : ℕ → Box (N →ₗ[R] P)) :
    middle x y =
      middleMap (weave (fun a b => LinearMap.comp b a) x y) := by
  apply LinearMap.ext
  intro v
  funext j
  fin_cases j <;>
    simp [middle,Fin.sum_univ_three,intoOne,fromOne,Fin.sum_univ_four,sheet,
      middleMap,assemble,weave,restore,revertRow,twist,parity,horizontal] <;> abel

theorem middleDegree (x : Box (M →ₗ[R] N)) (y : ℕ → Box (N →ₗ[R] P)) (n : ℕ) :
    middle x (fun p => profile n p (y p)) =
      middleMap (mask n (weave (fun a b => LinearMap.comp b a) x y)) := by
  rw [middleFormula,masked _ (fun a => LinearMap.ext fun _ => rfl)]

end
end KSOperator