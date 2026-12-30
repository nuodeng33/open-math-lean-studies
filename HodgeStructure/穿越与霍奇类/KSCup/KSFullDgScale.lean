import KSFullDgRoute

namespace KSDg
open KSKoszul KSUnary
open scoped Matrix Manifold ContDiff
noncomputable section

variable {R A B C E : Type} [CommRing R]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [AddCommGroup E] [Module R E]

open KSOperator

theorem fromZero : fromOne (0:Box (A →ₗ[R] B)) = 0 := by
  apply LinearMap.ext
  intro x
  simp [fromOne,revertRow,Fin.sum_univ_four]

theorem fromZ (k : ℤ) (u : Box (A →ₗ[R] B)) :
    fromOne (k • u) = k • fromOne u := by
  apply LinearMap.ext
  intro x
  simp [fromOne,revertRow,Fin.sum_univ_four,smul_add]

theorem intoZero : intoOne (0:Box (A →ₗ[R] B)) = 0 := by
  apply LinearMap.ext
  intro x
  funext i
  rfl

theorem intoZ (k : ℤ) (u : Box (A →ₗ[R] B)) :
    intoOne (k • u) = k • intoOne u := rfl

theorem adjoinZero : adjoin (0:Box (A →ₗ[R] R)) = 0 := by
  apply LinearMap.ext
  intro x
  funext i j
  fin_cases i <;> simp [adjoin,parity]

theorem adjoinZ (k : ℤ) (u : Box (A →ₗ[R] R)) :
    adjoin (k • u) = k • adjoin u := by
  apply LinearMap.ext
  intro x
  funext i j
  fin_cases i <;> simp [adjoin,parity]

theorem backZero : addBack (0:Box (A →ₗ[R] R)) = 0 := by
  rw [addBack,adjoinZero,LinearMap.comp_zero]

theorem backZ (k : ℤ) (u : Box (A →ₗ[R] R)) :
    addBack (k • u) = k • addBack u := by
  apply LinearMap.ext
  intro x
  rw [addBack,adjoinZ,LinearMap.comp_apply,LinearMap.smul_apply,map_zsmul]
  rfl

end
end KSDg