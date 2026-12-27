import FirstPoleTiedCentralConsequences
import FirstPoleTiedTerminalFull
import FirstPoleTiedXGate
import FirstPoleTiedQxar
import FirstPoleTiedAuxOver

/-! All possible normalizations of the tied point contradict an equation on its own chart. -/
namespace MultiplicationBudget.BReflection.Balanced
noncomputable section
set_option maxRecDepth 62000
set_option maxHeartbeats 13000000

open IsLocalRing GeometricMass.Peak

theorem no_double {K Γ : Type} [Field K] [CharZero K] [LinearOrderedCommGroupWithZero Γ]
    {V : Valuation K Γ} [CharP (ResidueField V.valuationSubring) 31] {w : Fin 11 → K}
    {R S : K} (p : Chart V true true R S w) (corner : Corner V w true true) : False := by
  cases corner with
  | qtab t a b d x c f g s r => exact Blowup.exclude_qtab p t a b d x c f g s r
  | qxab x a b d u t c => exact Blowup.exclude_qxab p x a b d u t c
  | qxar x a r d b g u f t c s => exact exclude_qxar p x a r d b g u f t c s
  | qxsb x s b d a f u g t c r => exact Blowup.exclude_qxsb p x s b d a f u g t c r

theorem no_tied_of_units (units : TiedBig.Units) (unit : Central.mainInput) :
    ¬At31 tiedPoint := by
  intro point
  obtain ⟨V,hc,h,s,R,S,w,p,d⟩ := all_directions point
  let _ := hc
  obtain ⟨rfl,rfl⟩ := only_double units unit p d
  exact no_double p (d.reduce p)

#print axioms no_double
#print axioms no_tied_of_units
end
end MultiplicationBudget.BReflection.Balanced
