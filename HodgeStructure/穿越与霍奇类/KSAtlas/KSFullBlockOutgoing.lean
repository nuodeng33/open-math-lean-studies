import KSFullBlockLabels

namespace KSBlock
open KSKoszul KSSplice
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (Γ V)
open KSPlane (reset)
open KSSeed (Period)
open KSSingle (coords mark)
open KSLane (signed total)
variable {X Y Z A : Type} [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]
variable (z : V) (b : Bool)

open KSLane (start out signStart signOut composeStart)
variable (x : Γ → KSUnary.Word → Box X) (y : Γ → KSUnary.Word → Box (X →ₗ[ℂ] Y))
   (S : Γ → ℕ → KSUnary.Word → Both Y)

def reduces (m : Γ) := leg (KSSplice.drop (reset m z) b) (x m)
def emits (i : Period) :=
  leg (KSImplement.outgoing (residual z b i)) (y (index b i))

theorem actualOut (h : depends b y) (m : Γ) :
    emits z b y (label b m) =
      leg (KSImplement.outgoing (coords b (reset m z))) (y m) := by
  rw [emits,stable _ _ h,normal]

def early (m : Γ) := (firstMap (reset m z) Y).realizes 5 (S m)

theorem diagonal (a : ∀ m, KSJoin.early (reset m z) b (x m) (y m) (S m))
    (h : depends (!b) y) :
    signed (total (doubleD z)) (total (oneD z (!b) X)) (start (label (!b)) (reduces z b x)) ∧
    signed (total (oneD z (!b) X)) (defaultD Y) (out (emits z (!b) y)) ∧
    (out (emits z (!b) y)).comp (start (label (!b)) (reduces z b x)) = out (early z S) := by
  refine ⟨signStart _ _ _ _ ?_,signOut _ _ _ ?_,?_⟩
  · intro m
    rw [oneD,←normal]
    exact (a m).1
  · intro i
    have r := (a (index (!b) i)).2.1
    rw [normal,back] at r
    exact r
  rw [composeStart]
  apply congrArg out
  funext m
  rw [actualOut z (!b) y h]
  exact (a m).2.2

end
end KSBlock