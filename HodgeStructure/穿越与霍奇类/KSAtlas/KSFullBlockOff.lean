import KSFullBlockIncoming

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

open KSLane (into out matrix signInto signOut composeMiddle)
variable (x : Γ → KSUnary.Word → Box (X →ₗ[ℂ] Y))
    (y : Γ → KSUnary.Word → Box (Y →ₗ[ℂ] Z))
    (S : Γ → ℕ → KSUnary.Word → Both (X →ₗ[ℂ] Z))

def inner (i j : Period) :=
  (cross (reset (joint b i j) z) b).realizes 5 (S (joint b i j))

theorem crossed (a : ∀ m, KSJoin.middle (reset m z) b (x m) (y m) (S m))
    (h : depends b x) (r : depends (!b) y) :
    signed (total (oneD z b X)) (defaultD Y) (out (emits z b x)) ∧
    signed (defaultD Y) (KSLane.product (oneD z (!b) Z)) (into (receives z (!b) y)) ∧
    (into (receives z (!b) y)).comp (out (emits z b x)) = matrix (inner z b S) := by
  refine ⟨signOut _ _ _ ?_,signInto _ _ _ ?_,?_⟩
  · intro i
    have t := (a (index b i)).1
    rw [normal,back] at t
    exact t
  · intro i
    have t := (a (index (!b) i)).2.1
    rw [normal,back] at t
    exact t
  rw [composeMiddle]
  apply congrArg matrix
  funext i j
  have left := actualOut z b x h (joint b i j)
  have right := actualIn z (!b) y r (joint b i j)
  rw [row] at left
  rw [col] at right
  rw [left,right]
  exact (a _).2.2

end
end KSBlock