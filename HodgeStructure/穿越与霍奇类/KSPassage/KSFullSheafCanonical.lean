import KSFullSheafSums

namespace KSSheaf
open KSRegular KSSections
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ)
open KSSeed (Period)
open KSBlock (singleBar stage defaultD)
open KSChannel (beginAt endAt input mid output)
open KSRidge (B C P R Diagram left right last r)
open KSLevel (Weight)
variable {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup Z] [Module ℂ Z]
variable (s t : Fin 6) (i : Bool)

def simultaneous (L : Diagram X Y Z) :=
  (∀ p, family (simple R) (simple (P Y)) beginAt (mid Y) r (fun _ => defaultD Y)
    (L.start p false) (L.start p true)) ∧
  (∀ i j, family (simple (B X)) (each Period (singleBar Z)) (input X) (output Z)
    (left X i) (right s t Z j) (L.path i j false) (L.path i j true)) ∧
  (∀ p, family (simple (P Y)) (each Γ stage) (mid Y) endAt (fun _ => defaultD Y) (last s t)
    (L.close p false) (L.close p true))

open KSLocal (Reflection)
open KSSpine (positive negative)
variable {Λ : KSSeed.LatticeMap} (D : KSSingle.Twelve Λ)

theorem direct : simultaneous 4 5 (positive D) := by
  obtain ⟨_,u,v,w⟩ := (KSSpine.twoSided D).1
  exact ⟨fun p => beginning 4 p _ _ (u p),
    fun i j => crossing 4 5 i (Reflection.which i j) false j _ _ (v i j),
    fun p => ending 4 5 p _ _ (w p)⟩

theorem opposite : simultaneous 5 4 (negative D) := by
  obtain ⟨_,u,v,w⟩ := (KSSpine.twoSided D).2
  exact ⟨fun p => beginning 5 p _ _ (u p),
    fun i j => crossing 5 4 i (Reflection.which j i) true j _ _ (v j i),
    fun p => ending 5 4 p _ _ (w p)⟩

end
end KSSheaf