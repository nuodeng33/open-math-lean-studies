import KSFullFlowInner

namespace KSFlow
open KSWeighted KSSlot KSChannel
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ)
open KSPlane (Lift grid reset nerve)
open KSBlock (data defaultD)
open KSSingle (move)
open KSLevel (Hom Weight)
open KSRidge (Diagram left right r last pre post pairHom betweenCharts)
variable {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z] [Module ℂ Z]

def coherent (s t : Fin 6) (L : Diagram X Y Z) :=
  degree L ∧
  (∀ p, related beginAt (mid Y) r (fun _ => defaultD Y) (L.start p false) (L.start p true)) ∧
  (∀ i j, related (input X) (output Z) (left X i) (right s t Z j)
    (L.path i j false) (L.path i j true)) ∧
  (∀ p, related (mid Y) endAt (fun _ => defaultD Y) (last s t)
    (L.close p false) (L.close p true))

open KSSpine (positive negative)
variable {L : KSSeed.LatticeMap} (D : KSSingle.Twelve L)

theorem forward : coherent 4 5 (positive D) := by
  obtain ⟨_,u,v,w⟩ := (KSSpine.twoSided D).1
  exact ⟨KSChannel.forward D,
    fun p => opening 4 _ p _ (u p),
    fun i j => join 4 5 _ (KSLocal.Reflection.which i j) false i j _ (v i j),
    fun p => closing 4 5 _ p _ (w p)⟩

theorem backward : coherent 5 4 (negative D) := by
  obtain ⟨_,u,v,w⟩ := (KSSpine.twoSided D).2
  exact ⟨KSChannel.backward D,
    fun p => opening 5 _ p _ (u p),
    fun i j => join 5 4 _ (KSLocal.Reflection.which j i) true i j _ (v j i),
    fun p => closing 5 4 _ p _ (w p)⟩

end
end KSFlow