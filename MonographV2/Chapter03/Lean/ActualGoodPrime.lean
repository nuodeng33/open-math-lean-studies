import ActualFiniteUnique
import ActualPencilMassSplit

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

def actualGood (f : Fin 31 → PolySource) (hs : Function.Injective (familySpecial f))
    (hS : ∀ i, polynomialSign P31 (f i) = f i) (q : PencilPrimes f hs) : Prop :=
  letI := pencilBaseAlgebra f (polySub_injective f hs)
  let α := polynomialSign (L 31)
  let σ := fractionSign P31
  let hc : CommutesBase α σ := actual_base_commutes f (polySub_injective f hs) hS
  let g := restrictInvolution α σ hc (fractionSign_involutive P31)
  let hg := restrict_commutes α σ hc (fractionSign_involutive P31)
  let p := zeroPrime (L 31)
  let hp := polynomialSign_baseResidueFixed (L 31)
  ∃ hfix : primeAction α g hg p hp q = q, fixedResidueAuto α g hg p hp q hfix = 1

theorem good_at_center (f : Fin 31 → PolySource) (hs : Function.Injective (familySpecial f))
    (hS : ∀ i, polynomialSign P31 (f i) = f i) :
    actualGood f hs hS (actualCenterPrime f hs) :=
  actualCenter_good f hs hS

#print axioms good_at_center
end
end MultiplicationBudget.BReflection.Semilinear
