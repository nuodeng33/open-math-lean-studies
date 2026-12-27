import FirstPeakTenthSigns
import FirstPeakConic

/-! Read the two degree-four ratios in the original residue field before excluding the three quadratics. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing PencilTwist
namespace Tenth
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {q : FirstPlaces} {σ : FirstEmb K} {ρ : K}
    (hs : supports A.valuation q σ) (hf : Odd (firstInertia q))
    (a : (inputAt (original K σ) ρ).a=1)
    (d : A.valuation (inputAt (original K σ) ρ).d≤1)
include hs hf a d

theorem fixed :
    let z := red A (inputAt (original K σ) ρ).d
    45*z^2-30*z+47≠0 ∧ 15*z^2-3*z+4≠0 := by
  obtain ⟨u,e⟩ := weight_four hs a 2 (by decide) d
  change restrictResidue hs u=red A (inputAt (original K σ) ρ).d at e
  obtain ⟨x,y,_⟩ := signsAt q hf u 0
  dsimp only
  constructor
  · intro p
    apply x
    apply (restrictResidue hs).injective
    rw [map_add,map_sub,map_mul,map_mul,map_pow,e,map_zero,map_ofNat,map_ofNat,map_ofNat]
    exact p
  intro p
  apply y
  apply (restrictResidue hs).injective
  rw [map_add,map_sub,map_mul,map_mul,map_pow,e,map_zero,map_ofNat,map_ofNat,map_ofNat]
  exact p

theorem physical (x : A.valuation (inputAt (original K σ) ρ).x≤1) :
    let w := inputAt (original K σ) ρ
    Signs (red A w.d) (red A w.x) := by
  obtain ⟨u,e⟩ := weight_four hs a 2 (by decide) d
  obtain ⟨v,f⟩ := weight_four hs a 5 (by decide) x
  change restrictResidue hs u=red A (inputAt (original K σ) ρ).d at e
  change restrictResidue hs v=red A (inputAt (original K σ) ρ).x at f
  obtain ⟨i,j⟩ := fixed hs hf a d
  refine ⟨i,j,?_⟩
  intro p
  apply (signsAt q hf u v).2.2
  apply (restrictResidue hs).injective
  simp only [map_add,map_mul,map_sub,map_pow,map_ofNat,e,f,map_zero]
  exact p

#print axioms fixed
#print axioms physical
end Tenth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
