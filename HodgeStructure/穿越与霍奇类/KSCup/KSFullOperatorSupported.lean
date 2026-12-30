import KSFullOperatorDuality

namespace KSOperator
open KSKoszul KSUnary
open scoped Matrix Manifold ContDiff
noncomputable section

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
variable {N : Type} [AddCommGroup N] [Module R N]

/-- Remove the first shifted pair of equations and keep the second.
The surviving Koszul coordinate is untouched. -/
def remove (u : Box M) : Both R →ₗ[R] Box M where
  toFun x j := testRow (revertRow (parity u)) (fun i => x i j)
  map_add' _ _ := by funext j; apply testPlusArg
  map_smul' _ _ := by funext j; simp [testRow,Finset.smul_sum,smul_smul]

/-- Adjoin the first pair, keeping the second. -/
def adjoin (u : Box (M →ₗ[R] R)) : Box M →ₗ[R] Both R where
  toFun x i j := parity u i (x j)
  map_add' _ _ := by funext i j; simp
  map_smul' _ _ := by funext i j; simp

set_option maxHeartbeats 900000 in
theorem removeD (f g : R × R) (u : Box M) (x : Both R) :
    remove (D f u) x = D g (remove u x) +
      parity (remove u (wholeParity (product f g x))) := by
  funext j
  fin_cases j <;> simp [remove,testRow,revertRow,Fin.sum_univ_four,D,parity,
    wholeParity,product,Matrix.vecHead,Matrix.vecTail,smul_sub,smul_add,sub_smul,add_smul,smul_smul,mul_comm] <;> abel

set_option maxHeartbeats 900000 in
theorem adjoinD (f g : R × R) (u : Box (M →ₗ[R] R)) (x : Box M) :
    adjoin (D f u) x = product f g (adjoin u x) +
      wholeParity (adjoin u (parity (D g x))) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [adjoin,D,parity,wholeParity,product,Matrix.vecHead,Matrix.vecTail,map_sub] <;> abel

theorem removeTop (u : M) (x : Both R) (j : Fin 4) :
    remove (bottom u) x j = x 0 j • u := by
  simp [remove,testRow,revertRow,Fin.sum_univ_four,bottom,parity]

theorem adjoinTop (u : M →ₗ[R] R) (x : Box M) :
    adjoin (bottom u) x = bottom (act u x) := by
  funext i j
  fin_cases i <;> simp [adjoin,bottom,parity,act]

end
end KSOperator