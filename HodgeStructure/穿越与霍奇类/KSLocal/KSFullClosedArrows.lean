import KSFullLocalProducts

namespace KSKoszul
open KSLocal Finset
variable {I R M N : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N]
   [Module R M] [Module R N]

def act (A : M →ₗ[R] N) (x : Box M) : Box N := fun i => A (x i)

theorem commuteD (A : M →ₗ[R] N) (f : R × R) (x : Box M) :
    D f (act A x) = act A (D f x) := by
  funext i
  fin_cases i <;> simp [act,D,map_smul]

theorem actNeg (A : M →ₗ[R] N) (x : Box M) : act A (-x) = -act A x := by
  funext i
  simp [act]

theorem actBottom (A : M →ₗ[R] N) (x : M) : act A (bottom x) = bottom (A x) := by
  funext i
  fin_cases i <;> simp [act,bottom]

theorem unitArrow (A : M →ₗ[R] N) (f : R × R) (x : M) :
    D f (bottom (A x)) = 0 := restrictClosed _ _

theorem upperArrow (A : M →ₗ[R] N) (f : R × R) (x : Box M) :
    A (D f x 0) = 0 := by rw [gysinClosed,map_zero]

theorem outgoingG (A : M →ₗ[R] N) (f g : R × R) (x : Both M) :
    D f (act A (forgetG x)) + act A (forgetG (product f g x)) = 0 := by
  rw [commuteD,eq_neg_of_add_eq_zero_left (forgetGChain f g x),actNeg,neg_add_cancel]

theorem outgoingF (A : M →ₗ[R] N) (f g : R × R) (x : Both M) :
    D g (act A (forgetF x)) + act A (forgetF (product f g x)) = 0 := by
  rw [commuteD,eq_neg_of_add_eq_zero_left (forgetFChain f g x),actNeg,neg_add_cancel]

theorem incomingG (A : M →ₗ[R] N) (f g : R × R) (x : Box M) :
    product f g (addG (act A x)) + addG (act A (D f x)) = 0 := by
  rw [←commuteD]
  exact addGChain f g _

theorem incomingF (A : M →ₗ[R] N) (f g : R × R) (x : Box M) :
    product f g (addF (act A x)) + addF (act A (D g x)) = 0 := by
  rw [←commuteD]
  exact addFChain f g _

variable [Fintype I] [DecidableEq I]

def coeval : R →ₗ[R] PairBox I R where
  toFun r := r • (1:PairBox I R)
  map_add' := by intros; rw [add_smul]
  map_smul' := by intros; rw [RingHom.id_apply,smul_eq_mul,smul_smul]

def evaluation : PairBox I R →ₗ[R] R where
  toFun := last
  map_add' := by intros; simp [last,sum_add_distrib]
  map_smul' := by intros; simp [last,mul_sum]

omit [Fintype I] in
theorem outerStart (p : Bool) (x : Both R) :
    emit (I:=I) p (act coeval (forgetG x) 0) =
      emit (!p) (act coeval (forgetF x) 0) := by
  have e := initial (I:=I) (x 0 0)
  cases p
  · exact e
  · exact e.symm

omit [DecidableEq I] in
theorem outerEnd (x : FourBox I R) :
    addG (act evaluation (bottom (cap₂ x))) =
      addF (act evaluation (bottom (cap₃ x))) := by
  rw [actBottom,actBottom,addBoth]
  exact congrArg (fun t => addF (bottom t)) (finalPair x)

end KSKoszul
