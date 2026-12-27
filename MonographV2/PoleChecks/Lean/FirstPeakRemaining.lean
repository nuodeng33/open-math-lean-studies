import FirstPeakDispatch
import FirstPeakOddDirection31
import FirstPeakOcticForceChoice

/-! Necessary alternatives after passing to an actual odd auxiliary number field in the two finite tests. The original residue field is retained for the octic scale obstruction. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail IsLocalRing Octic Octic.Force
noncomputable section
set_option maxHeartbeats 4600000
set_option maxRecDepth 49000

variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K] [IsAlgClosed K]
    {A : ValuationSubring K} {q : FirstPlaces} {σ : FirstEmb K} {ρ : K}

def OcticCase (A : ValuationSubring K) (x : AffineB.Fiber (target K dst₁)) (ρ : K) :=
  let Y := targetAt x ρ
  let w := inputAt x ρ
  Eighth A x ρ ∧ Powers A Y ρ ∧
    ((A.valuation w.t≤1 ∧ DirectionTest A Y w ρ 1) ∨
    (∃ o, Octic.Growth A Y w o ∧ Octic.Response A Y w o ∧ DirectionTest A Y w ρ w.t⁻¹ ∧
      (1≤A.valuation ((w.t⁻¹)^2*w.c) → DirectionTest A Y w ρ 1)))

theorem Passage.options31 (hc : CenteredAtZero A.valuation)
    (hs : supports A.valuation q σ) (hq : retainedAway q) (ho : Odd (firstInertia q))
    (h : Passage A.valuation (original K σ) ρ)
    (hn : ¬packet A.valuation (original K σ)) :
    At31 tiedPoint ∨ At31 leadingPoint ∨ OcticCase A (original K σ) ρ := by
  rcases h.retained hc hs hq ho hn with x|x|x
  · exact .inl (tied31 q ho x)
  · exact .inr (.inl (Tenth.odd_direction q ho x))
  exact .inr (.inr ⟨x,original_powers hc h,tests hc hs hq ho x⟩)

theorem retained_options31 (hc : CenteredAtZero A.valuation) (i : Fintype FirstPlaces)
    (hq : q∈firstOddPoles i) :
    retainedAway q ∧ Odd (firstRamification q) ∧ Odd (firstInertia q) ∧
    ∃ σ : FirstEmb K, supports A.valuation q σ ∧ escapes A.valuation (original K σ) ∧
      ¬packet A.valuation (original K σ) ∧
      (Six.bounded A.valuation (highCoeffs (original K σ).val) ∨
       At31 tiedPoint ∨ At31 leadingPoint ∨ ∃ ρ, OcticCase A (original K σ) ρ) := by
  obtain ⟨q0,e,f,σ,hs,esc,hn,t⟩ := odd_chart hc i hq
  refine ⟨q0,e,f,σ,hs,esc,hn,?_⟩
  rcases t with b|⟨ρ,h⟩
  · exact .inl b
  rcases h.options31 hc hs q0 f hn with x|x|x
  · exact .inr (.inl x)
  · exact .inr (.inr (.inl x))
  exact .inr (.inr (.inr ⟨ρ,x⟩))

#print axioms Passage.options31
#print axioms retained_options31
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
