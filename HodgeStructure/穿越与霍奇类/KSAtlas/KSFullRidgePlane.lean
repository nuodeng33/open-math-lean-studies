import KSFullRidgeVertices

namespace KSRidge
open KSLane KSBlock KSPorts
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (Γ V)
open KSPlane (Lift grid reset)
open KSSingle (move)
open KSSeed (Period)
open KSRecode (switch summed expanded)
open KSSplice (firstMap lastMap cross)
variable {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z] [Module ℂ Z]
variable (s t : Fin 6)

omit [Module ℂ Y] in
theorem squares (z : V) (i j : Bool) (u : R) (b : B X) (m : P Y) (c : C Z) (v : R') :
    r z (r z u) = 0 ∧
    left X i z (left X i z b) = 0 ∧
    defaultD Y (defaultD Y m) = 0 ∧
    right s t Z j z (right s t Z j z c) = 0 ∧
    last s t z (last s t z v) = 0 :=
  ⟨separate _ (fun _ _ => KSBar.Complex.squareD _ _) _,
   separate _ (fun _ _ => KSBar.Complex.squareD _ _) _,
   KSBar.Complex.squareD _ _,
   KSLane.coordinate _ (fun _ _ => KSBar.Complex.squareD _ _) _,
   KSLane.coordinate _ (fun _ _ => KSBar.Complex.squareD _ _) _⟩

def here (k : Fin 6) (z : V) := onSupport k (move s k z)

theorem origin (k : Fin 6) : here s k 0 := by
  rw [here,KSPorts.base]
  exact center k

variable (k : Fin 6) (b i j : Bool)

theorem inChart (a : KSArrow.slotAt k b = KSArrow.slotAt s i) (z : V) :
    Admissible (left X i z) (left X b (move s k z))
      (summed s k Period) (summed k s Period) :=
  incoming s k i b z X a.symm

theorem outChart (a : KSArrow.slotAt k (!b) = KSArrow.slotAt t j) (z : V) :
    Admissible (product (oneD (move s k z) (!b) Z)) (right s t Z j z)
      (expanded k t Period) (expanded t k Period) := by
  have h := outgoing k t (!b) j (move s k z) Z a
  rw [KSRecode.atlas] at h
  exact h

end
end KSRidge