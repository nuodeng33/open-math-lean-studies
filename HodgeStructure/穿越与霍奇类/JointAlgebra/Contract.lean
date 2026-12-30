import Std

/-!
Contracting the block-swap identity against a signed class.
No cancellation in torsion groups is used.
-/
namespace Signed

universe u

structure Pairing where
  V : Type u
  K : Type u
  W : Type u
  T : Type u
  P : V → V
  Q : K → K
  U : T → T
  timesU : K → K
  timesN : K → K
  b : V
  tensor : V → K → T
  swap : T → T
  eval : T → K
  pair : K → W
  cup : W → K
  q : K → K
  block : ∀ y, U (tensor (P b) (Q y)) = U (swap (tensor (P b) (Q y)))
  const : ∀ t, eval (U t) = timesU (eval t)
  signedLeft : ∀ y, eval (tensor (P b) y) = timesN (q y)
  signedRight : ∀ y, eval (swap (tensor (P b) y)) = timesN (cup (pair y))
  selfAdjoint : ∀ y, cup (pair (Q y)) = timesN (cup (pair y))

variable (D : Pairing)

def full (y : D.K) := D.timesU (D.timesN (D.q y))

theorem contract (y : D.K) :
    full D (D.Q y) = D.timesU (D.timesN (D.timesN (D.cup (D.pair y)))) := by
  have h := congrArg D.eval (D.block y)
  rw [D.const,D.const,D.signedLeft,D.signedRight,D.selfAdjoint] at h
  exact h

theorem agree (x y : D.K) (h : D.pair x = D.pair y) :
    full D (D.Q x) = full D (D.Q y) := by
  rw [contract,contract,h]

theorem fromUnits (extendsTo : D.K → Prop)
    (up : ∀ x, extendsTo (D.cup x))
    (byN : ∀ x, extendsTo x → extendsTo (D.timesN x))
    (byU : ∀ x, extendsTo x → extendsTo (D.timesU x))
    (y : D.K) : extendsTo (full D (D.Q y)) := by
  rw [contract]
  exact byU _ (byN _ (byN _ (up _)))

#print axioms contract
#print axioms agree
#print axioms fromUnits
end Signed
