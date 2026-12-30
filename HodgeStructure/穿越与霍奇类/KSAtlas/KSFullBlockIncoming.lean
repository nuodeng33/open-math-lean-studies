import KSFullBlockOutgoing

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

open KSLane (into endAt signInto signEnd composeEnd)
variable (x : Γ → KSUnary.Word → Box (X →ₗ[ℂ] Y))
    (y : Γ → KSUnary.Word → Box (Y →ₗ[ℂ] ℂ))
    (S : Γ → ℕ → KSUnary.Word → Both (X →ₗ[ℂ] ℂ))

def inserts (m : Γ) := leg (KSSplice.join (reset m z) b) (y m)
def receives (i : Period) :=
  leg (KSImplement.incoming (residual z b i)) (x (index b i))

theorem actualIn (h : depends b x) (m : Γ) :
    receives z b x (label b m) =
      leg (KSImplement.incoming (coords b (reset m z))) (x m) := by
  rw [receives,stable _ _ h,normal]

def late (m : Γ) := (lastMap (reset m z) X).realizes 5 (S m)

theorem diagonalIn (a : ∀ m, KSJoin.late (reset m z) b (x m) (y m) (S m))
    (h : depends b x) :
    signed (defaultD X) (KSLane.product (oneD z b Y)) (into (receives z b x)) ∧
    signed (KSLane.product (oneD z b Y)) (KSLane.product (doubleD z))
      (endAt (label b) (inserts z b y)) ∧
    (endAt (label b) (inserts z b y)).comp (into (receives z b x)) = into (late z S) := by
  refine ⟨signInto _ _ _ ?_,signEnd _ _ _ _ ?_,?_⟩
  · intro i
    have r := (a (index b i)).1
    rw [normal,back] at r
    exact r
  · intro m
    rw [oneD,←normal]
    exact (a m).2.1
  rw [composeEnd]
  apply congrArg into
  funext m
  rw [actualIn z b x h]
  exact (a m).2.2

end
end KSBlock