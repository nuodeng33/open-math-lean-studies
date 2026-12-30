import KSFullActiveChartTerminals

namespace KSActiveChart
open CategoryTheory KSRegular KSRealign KSJet
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ planeMap surface)
open KSSeed (Period)
open KSLevel (Weight)
open KSKoszul (Box Both)
open KSUniform (labels both)
open KSDeflate (onePlain doublePlain)
open KSSingle (move moveRegular)
open scoped KSSite KSProbe
variable {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    {S : Model M} {T : Model N} {A : Weight M} {B : Weight N}
    {X : V → M →+ M} {Y : V → N →+ N} {F : KSTranslate.Transport M}
    {p : V} {P : Object p}

open KSNetwork (Nodes regular)
open KSCocycleRows (rows)
open KSDetection (root endStage)
open KSLocale (across)
variable {X' Y' Z' : Type} [AddCommGroup X'] [Module ℂ X'] [AddCommGroup Y'] [Module ℂ Y']
    [AddCommGroup Z'] [Module ℂ Z'] {s t : Fin 6}
    {G : Nodes X' Y' Z'} (τ : KSTurning.Twist) (h : regular s t G) (p : V)

theorem west [FiniteDimensional ℂ X'] (n : Module.finrank ℂ X'=4) (b : Bool)
    (e : KSReframe.simple s b (planeMap s (τ.axis.f p))) :
    atRow s p ((rows τ h).west b) 1 := by
  obtain ⟨m,u⟩ := (KSUniform.onto _ _ _).mpr e
  obtain ⟨c⟩ := KSHeld.selectSingle (M:=X') (p:=p) τ.axis.forward b u
  exact Chart.single X' n τ.axis b m u
    (refine (moved τ s p (finite _) (finite _) (KSDetection.west h b)
      (KSDeflate.upper b X')) (KSActiveLabel.selected c))

theorem east [FiniteDimensional ℂ Z'] (n : Module.finrank ℂ Z'=4) (b : Bool)
    (e : KSReframe.simple t b (planeMap s (τ.axis.f p))) :
    atRow s p ((rows τ h).east b) 1 := by
  rw [←KSProjection.move s t] at e
  obtain ⟨m,u⟩ := (KSUniform.onto _ _ _).mpr e
  let q := after (across s t) τ.axis
  obtain ⟨c⟩ := KSHeld.selectSingle (M:=Z') (p:=p) q.forward b u
  exact Chart.single Z' n q b m u
    (refine (moved τ s p (KSRealign.product _ _) (KSRealign.product _ _) (KSDetection.east h b)
      (KSDeflate.lower s t b Z')) (KSActiveLabel.product c))

theorem center [FiniteDimensional ℂ Y'] (n : Module.finrank ℂ Y'=16) (b : Bool) :
    atRow s p ((rows τ h).center b) 0 :=
  Chart.center Y' n
    (moved τ s p (finite _) (finite _) (KSDetection.center h b) (KSDeflate.full Y'))

end
end KSActiveChart