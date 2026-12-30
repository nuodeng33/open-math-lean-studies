import KSFullUnaryCoupling

namespace KSUnary
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSKoszul
variable {M : Type} [AddCommGroup M]
variable {N P : Type} [AddCommGroup N] [AddCommGroup P]
variable {R : Type} [CommRing R] [Module R P]
variable {E : Pair M} {F : Pair N} {T : Action P} {f g : R × R}
def Arrow.deletion (x : Arrow E) (s : Word) : Fin 4 → M :=
  ![0,-E.r (x.letter 0 s),E.l (x.letter 0 s),-(E.l (x.letter 1 s)+E.r (x.letter 2 s))]

theorem Arrow.boundary (x : Arrow E) (i : Fin 4) (s : Word) :
    delta (horizontal i) (x.letter i) s = x.deletion s i := by
  fin_cases i
  · exact x.low _
  · exact x.left _
  · exact x.right _
  exact x.high _

namespace Coupling
variable (C : Coupling E F T f g) (x : Arrow E) (y : Arrow F)

/- The vertical differential with the usual Koszul sign on the
second factor and the horizontal alternating differential cancel. -/
set_option maxHeartbeats 1800000 in
theorem closed (s : Word) (i j : Fin 4) :
    product f g (C.value x y s) i j +
      signed i j (delta (length i j) (C.entry x y i j) s) = 0 := by
  rw [C.step,x.boundary,y.boundary]
  fin_cases i <;> fin_cases j <;>
    simp [Arrow.deletion,C.first,C.second,C.third,C.fourth,product,D,Matrix.vecHead,Matrix.vecTail,
      value,entry,cup,signed,twist,horizontal,wt] <;> abel

theorem top (s : Word) :
    C.value x y s 3 3 = T.move (s 0) (C.W x.a y.a) := (C.motion _ _ _).symm

end Coupling

end
end KSUnary