import KSFullOperatorTarget

namespace KSOperator
open KSKoszul KSUnary
open scoped Matrix Manifold ContDiff
noncomputable section

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
variable {N : Type} [AddCommGroup N] [Module R N]

def choose (b : Bool) (U : Both M) := if b then invert U else U

theorem chooseTwice (b : Bool) (U : Both M) : choose b (choose b U) = U := by
  cases b
  · rfl
  exact twice _

theorem chooseMask (b : Bool) (n : ℕ) (U : Both M) :
    mask n (choose b U) = choose b (mask n U) := by
  cases b
  · rfl
  exact maskSwap _ _

def beginMap (b : Bool) (x : Box M) (y : ℕ → Box (M →ₗ[R] N)) :=
   if b then initialRight x y else initial x y

theorem beginMapDegree (b : Bool) (x : Box M) (y : ℕ → Box (M →ₗ[R] N)) (n : ℕ) :
    beginMap b x (fun p => profile n p (y p)) =
      sourceMap (R:=R) (choose b (mask n (weave (fun a (v : M →ₗ[R] N) => v a) x y))) := by
  rw [masked _ (fun _ => rfl)]
  cases b
  · exact initialFormula x (fun p => profile n p (y p))
  exact initialRightFormula x (fun p => profile n p (y p))

def endMap (b : Bool) (x : Box (M →ₗ[R] N)) (y : ℕ → Box (N →ₗ[R] R)) :=
   if b then finalRight x y else final x y

theorem endMapDegree (b : Bool) (x : Box (M →ₗ[R] N)) (y : ℕ → Box (N →ₗ[R] R)) (n : ℕ) :
    endMap b x (fun p => profile n p (y p)) =
      targetMap (choose b (mask n (weave (fun a v => LinearMap.comp v a) x y))) := by
  rw [masked _ (fun a => LinearMap.ext fun _ => rfl)]
  cases b
  · exact finalFormula x (fun p => profile n p (y p))
  exact finalRightFormula x (fun p => profile n p (y p))

end
end KSOperator