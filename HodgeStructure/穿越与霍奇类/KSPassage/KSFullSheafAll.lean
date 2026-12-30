import KSFullSheafTwoStep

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
variable {s t : Fin 6} {L : Diagram X Y Z}

variable (h : diagram s t L)

def relation :=
  (∀ p, agrees source middle (a h false) (b h p false) (a h true) (b h p true)) ∧
  (∀ i j, agrees (enters i) (leaves s t j)
    (b h false i) (c h false j) (b h true i) (c h true j)) ∧
  (∀ p, agrees middle (target s t)
    (c h p false) (d h false) (c h p true) (d h true))

theorem valid (q : simultaneous s t L) : relation h :=
  ⟨fun p => compared _ _ _ _ _ _ (q.1 p),
    fun i j => compared _ _ _ _ _ _ (q.2.1 i j),
    fun p => compared _ _ _ _ _ _ (q.2.2 p)⟩

end
end KSSheaf