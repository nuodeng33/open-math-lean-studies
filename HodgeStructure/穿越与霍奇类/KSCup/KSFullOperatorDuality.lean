import KSFullTurnEndpoints

namespace KSOperator
open KSKoszul KSUnary
open scoped Matrix Manifold ContDiff
noncomputable section

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
variable {N : Type} [AddCommGroup N] [Module R N]

/-- Under the chosen orientation, a four-entry column represents
a morphism from the shifted two-equation free resolution. -/
def fromOne (u : Box (M →ₗ[R] N)) : Box M →ₗ[R] N where
  toFun x := ∑ i, revertRow u i (x i)
  map_add' _ _ := by simp [Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum]

def intoOne (u : Box (M →ₗ[R] N)) : M →ₗ[R] Box N where
  toFun x i := u i x
  map_add' _ _ := by funext i; simp
  map_smul' _ _ := by funext i; simp

theorem fromOneD (f : R × R) (u : Box (M →ₗ[R] N)) (x : Box M) :
    fromOne (D f u) x = fromOne u (parity (D f x)) := by
  simp [fromOne,Fin.sum_univ_four,revertRow,parity,D,map_sub]
  abel

theorem intoOneD (g : R × R) (u : Box (M →ₗ[R] N)) (x : M) :
    intoOne (D g u) x = D g (intoOne u x) := by
  funext i
  fin_cases i <;> simp [intoOne,D]

theorem fromOneTop (u : M →ₗ[R] N) (x : Box M) :
    fromOne (bottom u) x = u (x 0) := by
  simp [fromOne,Fin.sum_univ_four,revertRow,bottom]

theorem intoOneTop (u : M →ₗ[R] N) (x : M) :
    intoOne (bottom u) x = bottom (u x) := by
  funext i
  fin_cases i <;> simp [intoOne,bottom]

end
end KSOperator