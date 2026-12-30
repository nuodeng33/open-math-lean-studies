import KSFullVisibleEnding

namespace KSVisible
open KSHit KSChannel
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ)
open KSPlane (grid Lift reset)
open KSSingle (move coords)
open KSBlock (doubleD defaultD oneD label entering exiting data)
open KSRidge (Diagram left right r last)
open KSSplice (firstMap lastMap cross)
open KSReadout (witnessed test sourceTest targetTest middleTest)
open KSShift (one plain two)
open KSPorts (onSupport)
variable {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup Z] [Module ℂ Z]
variable (s t k : Fin 6) (b i j : Bool) (z : V)

variable [FiniteDimensional ℂ X] [FiniteDimensional ℂ Z]
    {U : KSDeck.System (X →ₗ[ℂ] Z)} (T : Lift U) {P : (grid (X →ₗ[ℂ] Z)).Total}
def pairWitness (P : (grid (X →ₗ[ℂ] Z)).Total) :=
  witnessed (E:=fun z => one X (coords b z)) (G:=fun z => one Z (coords (!b) z))
    T (fun z => cross z b) P

theorem middle (h : pairWitness b T P) (a : onSupport k z) :
    sees (input X) (left X b z) (KSLane.product (oneD z (!b) Z))
      (KSBlock.crossing z b T P) := by
  obtain ⟨m,w,_⟩ := (KSPlane.one k z).mp a
  have q := middleTest (A:=X) (D:=Z) (reset m z) w b
  have v := nonzero _ _ _ (spanOne X) q.1 q.2.1 (h.1 m (reset m z)) (h.2 m (reset m z) w)
  apply KSHit.between (G:=oneD z b X) (L:=oneD z (!b) Z)
    (u:=KSBlock.inner z b (data z T P)) (label b m) (label (!b) m)
  rw [oneD,oneD,←KSBlock.normal,←KSBlock.normal,KSBlock.inner,KSBlock.all]
  exact v

theorem transported (p : KSArrow.slotAt k b = KSArrow.slotAt s i)
    (q : KSArrow.slotAt k (!b) = KSArrow.slotAt t j)
    (h : pairWitness b T P) (a : KSRidge.here s k z) :
    sees (input X) (left X i z) (right s t Z j z)
      (KSRidge.betweenCharts s t k (KSBlock.crossing (move s k z) b T P)) :=
  changeChart (KSRidge.inChart s k b i p z) (KSRidge.outChart s t k b j q z)
    (summed k s) (middle k b (move s k z) T h a)

end
end KSVisible