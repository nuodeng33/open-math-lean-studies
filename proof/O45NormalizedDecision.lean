module

public import MAISO45GainGraph
public import O45CosineBridge

@[expose] public section
open MAIS.O45 MAIS.O45OptimalDictionaries MAIS.O45RecoveryDecision MAIS.RealQuantifierElimination
namespace MAIS.O45GainGraph
noncomputable section
theorem paper_antipodalRecovery_decide {d : ℕ} {S τ ε : ℝ}
    (hd : 4 ≤ d) (hS : 0 < S) (hS' : S < 1) (hτ : 0 < τ) (hε : ε < 1) :
    (dictionaryRecoveryFormula (dictionaryGainGraph d)).eliminate.run (recoveryParameters S τ ε) = true ↔
      ∀ D : Fin d → Plane, admissible D →
      (∀ E : Fin d → Plane, admissible E → populationGain S τ E ≤ populationGain S τ D) →
      Palomar.O45.Cos ε D := by
  rw [antipodalRecovery_decide hd hS hS' hτ hε]
  by_cases hc : τ < Real.sqrt 2
  · constructor
    · intro H D adm opt
      exact (Palomar.O45.unit_cos ε D (optimalDictionary_distinct_unit hS hS' hτ hc D adm opt).1).mp
        (H D adm opt)
    · intro H D adm opt
      exact (Palomar.O45.unit_cos ε D (optimalDictionary_distinct_unit hS hS' hτ hc D adm opt).1).mpr
        (H D adm opt)
  · obtain ⟨a,b,c⟩:=largePenalty_nonrecovering_optimum (ι:=Fin d) (s:=S) (not_lt.mp hc) hε
    exact ⟨fun H=>False.elim (c (H _ a b)),fun H=>False.elim (Palomar.O45.zero_not_cos ε (H _ a b))⟩
#print axioms paper_antipodalRecovery_decide
end
end MAIS.O45GainGraph
