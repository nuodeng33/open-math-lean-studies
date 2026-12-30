import KSFullPatchingTest

namespace KSDetection
open KSProjection KSDown KSPatching
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ planeMap surface)
open KSSeed (Period)
open KSBlock (singleBar stage defaultD)
open KSChannel (beginAt endAt input mid output)
open KSRidge (B C P R Diagram left right last r)
open KSLevel (Weight)
open KSRegular (Model simple each)
open KSNetwork (Nodes regular compatible products)
variable {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup Z] [Module ℂ Z]
variable {s t : Fin 6} {L : Diagram X Y Z} {N : Nodes X Y Z}

open KSTranslate (Transport)
variable {S : Model X} {T : Model Y}
    {A : Weight X} {G : Weight Y}
    {D : V → X →+ X} {E : V → Y →+ Y}
    {F : Transport X} {H : Transport Y}
    (u : Stage S A D F) (v : Stage T G E H) (f : V → X →+ Y) (d : ℤ → ℤ)

def tested (s k : Fin 6) :=
  ∀ y ∈ surface k, ∃ i : ℤ, ∃ Ω : Domain, y ∈ Ω ∧
    ∀ Ψ : Domain, Ψ ≤ Ω → y ∈ Ψ → ¬fills u v f d s Ψ i

theorem detected (s k : Fin 6) (q : ∀ z, planeMap s z ∈ surface k →
    KSFibre.cannot A D u.space T G E f d z) : tested u v f d s k := by
  intro y p
  obtain ⟨z,rfl⟩ := onto s y
  exact survivesOf u v f d z s (q z p)

theorem crosses (s k : Fin 6) (q : ∀ z, KSRidge.here s k z →
    KSFibre.cannot A D u.space T G E f d z) : tested u v f d s k := by
  apply detected
  intro z p
  apply q
  change planeMap k (KSSingle.move s k z) ∈ surface k
  rwa [move]

end
end KSDetection