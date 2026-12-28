module
public import PencilTwist.Pair
public import StagesB.Exchange
public import BQuarterActualLink.HDegreeBridge

/-! A rational polynomial family in all 31 coordinates. The transformation
after adjoining a square root of two is an equivalence of ordered fibers. -/
@[expose] public section
namespace MultiplicationBudget.PencilTwist
open StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
variable {R S : Type} [CommRing R] [CommRing S]

def twisted (x : V R) : V R := recover dstSwap (H (pair srcSwap x))

theorem twisted_natural (x : V R) (φ : R →+* S) :
    φ ∘ twisted x = twisted (φ ∘ x) := by
  rw [twisted,twisted,recover_natural,map_H,pair_natural]

def twistFamily : V (P 31) := twisted MvPolynomial.X

theorem eval_twist [Algebra ℚ R] (x : V R) : pointEval twistFamily x = twisted x := by
  have h := twisted_natural (MvPolynomial.X : V (P 31)) (MvPolynomial.aeval x).toRingHom
  have he : (MvPolynomial.aeval x).toRingHom ∘ (MvPolynomial.X : V (P 31)) = x :=
    funext fun i => MvPolynomial.aeval_X _ _
  rw [he] at h
  exact h

variable {E : Type} [Field E] [CharZero E]

theorem pair_twisted (x : V E) :
    pair dstSwap (twisted x) = H (pair srcSwap x) := by
  apply pair_recover _ dst_twice
  rw [map_H,pair_exchange _ src_twice]
  exact H_exchange _

theorem split_twisted (θ : E) (hθ : θ^2 = 2) (x : V E) :
    H (split srcSwap θ x) = split dstSwap θ (twisted x) := by
  rw [←realize_pair _ θ hθ,←realize_pair dstSwap θ hθ,pair_twisted,map_H]

theorem sqrt_ne {θ : E} (hθ : θ^2 = 2) : θ ≠ 0 := by
  intro e
  rw [e] at hθ
  norm_num at hθ

def fiber_equivalence (θ : E) (hθ : θ^2 = 2) (y : V E) :
    {x : V E // pointEval twistFamily x = y} ≃
      {u : V E // pointEval mixedFamily u = split dstSwap θ y} := by
  apply Equiv.subtypeEquiv (splitEquiv srcSwap src_twice θ (sqrt_ne hθ))
  intro x
  have he : pointEval mixedFamily (split srcSwap θ x) = H (split srcSwap θ x) := by
    let z := split srcSwap θ x
    have h := map_H (MvPolynomial.aeval z).toRingHom (MvPolynomial.X : V (P 31))
    have hz : (MvPolynomial.aeval z).toRingHom ∘ (MvPolynomial.X : V (P 31)) = z :=
      funext fun i => MvPolynomial.aeval_X _ _
    rw [hz] at h
    exact h
  change pointEval twistFamily x = y ↔
    pointEval mixedFamily (split srcSwap θ x) = split dstSwap θ y
  rw [eval_twist,he,split_twisted _ hθ]
  exact (splitEquiv dstSwap dst_twice θ (sqrt_ne hθ)).injective.eq_iff.symm

#print axioms twisted_natural
#print axioms split_twisted
#print axioms fiber_equivalence
end
end MultiplicationBudget.PencilTwist
