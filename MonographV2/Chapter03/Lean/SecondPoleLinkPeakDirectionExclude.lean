import SecondPoleLinkPeakDirectionClassify
import SecondPoleLinkPeakDirectionCornerExclusion

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection MF25.ReflectionSixthPacket.RatJet
open MultiplicationBudget.BReflection.Balanced (Term Codes evalTerms termEval decode key_prod)
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 65000

open IsLocalRing
open MultiplicationBudget.BReflection.Balanced (ground ground_lift ground_small)


theorem reject_chart (B : Pending.Boundary) (done : AxisExcluded)
    {K Γ : Type} [Field K] [CharZero K] [IsAlgClosed K]
    [LinearOrderedCommGroupWithZero Γ] (V : Valuation K Γ)
    [CharP (ResidueField V.valuationSubring) 31] (A L : K) (z : Fin 11→K)
    (i : Fin 3) (j : Option (Fin 3)) (o : Fin 4) (p : Chart V A L z i j o) : False :=
  (classify B done _ p.marked).excluded B p rfl rfl

theorem no_place (B : Pending.Boundary) (done : AxisExcluded) : ¬ Place :=
  fun h=>h.separate.elim_closed (reject_chart B done)

#print axioms reject_chart
#print axioms no_place

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31


