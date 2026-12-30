import KSFullFree

namespace KSKoszul
open Finset

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N]

def insertAt (R : Type*) [CommRing R] [Module R M] (i : Fin 4) : M →ₗ[R] Box M where
  toFun x j := if i=j then x else 0
  map_add' := by intro x y; funext j; split <;> simp_all
  map_smul' := by intro r x; funext j; split <;> simp_all

def view (A : Box M →ₗ[R] Box N) : Both (M →ₗ[R] N) := fun i j =>
   (LinearMap.proj j).comp (A.comp (insertAt R i))

def assemble (H : Both (M →ₗ[R] N)) : Box M →ₗ[R] Box N where
  toFun x j := ∑ i, H i j (x i)
  map_add' := by intro x y; funext j; simp [map_add,sum_add_distrib]
  map_smul' := by intro r x; funext j; simp [map_smul,smul_sum]

theorem readBlock (H : Both (M →ₗ[R] N)) (x : Box M) (j : Fin 4) :
    assemble H x j = ∑ i, H i j (x i) := rfl

theorem viewAssemble (H : Both (M →ₗ[R] N)) : view (assemble H) = H := by
  funext i j
  ext x
  change assemble H (insertAt R i x) j = _
  rw [readBlock,sum_eq_single i]
  · simp [insertAt]
  · intro k _ h
    simp [insertAt,Ne.symm h]
  · simp

theorem assembleView (A : Box M →ₗ[R] Box N) : assemble (view A) = A := by
  apply LinearMap.ext
  intro x
  funext j
  have splitX : ∑ i, insertAt R i (x i) = x := by
    funext k
    simp [insertAt]
  rw [readBlock]
  change ∑ i, A (insertAt R i (x i)) j = _
  have h := congrArg A splitX
  rw [map_sum] at h
  simpa [Fin.sum_univ_four] using congrFun h j

theorem runZero (H : Both (M →ₗ[R] N)) (e : ∀ x, assemble H x = 0) : H = 0 := by
  rw [←viewAssemble H]
  have a : assemble H = 0 := LinearMap.ext e
  rw [a]
  funext i j
  ext x
  simp [view]

theorem actionsAdd (H G : Both (M →ₗ[R] N)) (x : Box M) :
    assemble (H+G) x = assemble H x + assemble G x := by
  funext j
  simp [readBlock,sum_add_distrib]

theorem actionsSlot (F : M →ₗ[R] N) (x : Box M) : assemble (slot F) x = top F x := by
  funext j
  fin_cases j <;> simp [readBlock,Fin.sum_univ_four,slot,bottom,top]

def deriv (f g : R × R) (A : Box M →ₗ[R] Box N) (x : Box M) :=
   D g (A x) - parity (A (parity (D f x)))

set_option maxHeartbeats 650000

theorem actionsDifferential (f g : R × R) (H : Both (M →ₗ[R] N)) (x : Box M) :
    assemble (homD f g H) x = deriv f g (assemble H) x := by
  funext i
  fin_cases i <;> simp [deriv,readBlock,Fin.sum_univ_four,homD,parity,D,smul_add] <;> abel

end KSKoszul
