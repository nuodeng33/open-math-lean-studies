import KSFullLiveDual

namespace KSLive
open KSLocal KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

variable {R I T : Type*} [CommRing R] [Fintype I] [DecidableEq I] [AddCommGroup T]

def both (f g : R × R) : Module.End R (Both R) where
  toFun := product f g
  map_add' := productAdd f g
  map_smul' := by
    intro r x
    funext i
    fin_cases i <;> simp [product,scaleD,smul_comm r,smul_sub,smul_add]

def linear (f : R × R) : Module.End R (Box (PairBox I R)) where
  toFun := D f
  map_add' := plusD f
  map_smul' := scaleD f

def point (A : FourBox I R →ₗ[R] PairBox I R) :
    FourBox I R →ₗ[R] Box (PairBox I R) where
  toFun x := bottom (A x)
  map_add' := by intro x y;funext i;fin_cases i <;> simp [bottom]
  map_smul' := by intro r x;funext i;fin_cases i <;> simp [bottom]

def inAt (A : PairBox I R →ₗ[R] FourBox I R) :
    Box (PairBox I R) →ₗ[R] FourBox I R :=
  A.comp (LinearMap.proj 0)

def outAt (i : Bool) : Box (PairBox I R) →ₗ[R] Both R where
  toFun := Reflection.endLeg i
  map_add' := by
    intro x y
    funext r k
    cases i <;> fin_cases r <;> fin_cases k <;>
      simp [Reflection.endLeg,addF,addG,bottom,act]
  map_smul' := by
    intro c x
    funext r k
    cases i <;> fin_cases r <;> fin_cases k <;>
      simp [Reflection.endLeg,addF,addG,bottom,act]

def fromAt (L : Reflection T I R) (v : KSLocal.Chart T) (i : Bool) :
    Both R →ₗ[R] Box (PairBox I R) where
  toFun := L.startLeg v i
  map_add' := by
    intro x y
    funext k
    cases i <;> simp [Reflection.startLeg,forgetF,forgetG,act]
  map_smul' := by
    intro r x
    funext k
    cases i <;> simp [Reflection.startLeg,forgetF,forgetG,act, -smul_eq_mul]

omit [Fintype I] [DecidableEq I] in
theorem inClosed (A : PairBox I R →ₗ[R] FourBox I R) (f : R × R) (x : Box (PairBox I R)) :
    (0:Module.End R (FourBox I R)) (inAt A x)+inAt A (linear f x) = 0 := by
  change 0+A (D f x 0) = 0
  rw [upperArrow,add_zero]

omit [Fintype I] [DecidableEq I] in
theorem pointClosed (A : FourBox I R →ₗ[R] PairBox I R) (f : R × R) (x : FourBox I R) :
    linear f (point A x) + point A ((0:Module.End R (FourBox I R)) x) = 0 := by
  change D f (bottom (A x)) + point A 0=0
  rw [unitArrow,map_zero,add_zero]

end
end KSLive