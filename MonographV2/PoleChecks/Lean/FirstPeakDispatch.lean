import FirstPeakOcticForceEnd
import FirstPeakTenthTest
import FirstPeakTieResult
import FirstPeakFifthOriginal

/-! Necessary alternatives for a retained place on the first pencil. The first two alternatives are over the residue field of the original prime, with its actual odd relative degree. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail IsLocalRing
noncomputable section
set_option maxHeartbeats 6500000
set_option maxRecDepth 48000

def Balanced (q : FirstPlaces) :=
  ∃ w : RowInput (peakK q), rows (X^32) w=0 ∧ w.a≠0 ∧ w.b≠0
def TenthTest (q : FirstPlaces) :=
  ∃ (y : peakK q) (w : RowInput (peakK q)), Tenth.Witness y w ∧ w.a=1 ∧
    (y≠0 ∨ w.b≠0 ∨ w.g≠0)

variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
variable [IsAlgClosed K] {A : ValuationSubring K} {q : FirstPlaces} {σ : FirstEmb K}
    {ρ : K}

theorem Passage.retained (hc : CenteredAtZero A.valuation)
    (hs : supports A.valuation q σ) (hq : retainedAway q) (ho : Odd (firstInertia q))
    (h : Passage A.valuation (original K σ) ρ)
    (hn : ¬packet A.valuation (original K σ)) :
    Balanced q ∨ TenthTest q ∨ Eighth A (original K σ) ρ := by
  cases h.chart with
  | balanced a b => exact Or.inl (Tie.residual hc hs ho h a b)
  | tenthG a b g => exact False.elim (h.no_tenthG hc hs ho a b g)
  | tenthSmall a b _ => exact Or.inr (Or.inl (Tenth.original_test hc hs ho h a b).2.2)
  | ninth a b => exact False.elim (h.no_ninth hc hs ho a b)
  | fifth a b _ _ g _ _ => exact False.elim (h.no_fifth hc hs hq a b g)
  | sixth a b _ _ _ _ f _ => exact False.elim (hn (h.sixth_all hc hs ho a b f))
  | eighth a b _ _ g _ f d => exact Or.inr (Or.inr ⟨h,a,b,d,f,g⟩)

theorem retained_options (hc : CenteredAtZero A.valuation) (i : Fintype FirstPlaces)
    (hq : q∈firstOddPoles i) :
    retainedAway q ∧ Odd (firstRamification q) ∧ Odd (firstInertia q) ∧
    ∃ σ : FirstEmb K, supports A.valuation q σ ∧ escapes A.valuation (original K σ) ∧
      ¬packet A.valuation (original K σ) ∧
      (Six.bounded A.valuation (highCoeffs (original K σ).val) ∨ Balanced q ∨ TenthTest q ∨
        ∃ ρ, Eighth A (original K σ) ρ) := by
  obtain ⟨q0,e,f,σ,hs,esc,hn,t⟩ := odd_chart hc i hq
  refine ⟨q0,e,f,σ,hs,esc,hn,?_⟩
  rcases t with b|⟨ρ,h⟩
  · exact Or.inl b
  rcases h.retained hc hs q0 f hn with b|b|b
  · exact Or.inr (Or.inl b)
  · exact Or.inr (Or.inr (Or.inl b))
  exact Or.inr (Or.inr (Or.inr ⟨ρ,b⟩))

#print axioms Passage.retained
#print axioms retained_options
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
