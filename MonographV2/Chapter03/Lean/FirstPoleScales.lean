import FirstPoleFree
import FirstPoleWindow

/-! At a retained place, the three source coordinates contributing to
the odd scale have zero residue as soon as the physical prefix is integral. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
open MF25.ReflectionSixthPacket.Chart
noncomputable section
set_option maxHeartbeats 1550000
set_option maxRecDepth 22000

variable {K Γ : Type} [Field K] [CharZero K] [Algebra PencilField K]
  [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ}
  {q : FirstPlaces} {σ : FirstEmb K}

omit [CharZero K] in
theorem strict_odd_at (hq : retainedAway q) (hs : supports v q σ)
    (z : PencilSource) (hsign : fractionSign P31 z = -z) (hb : v (σ z) ≤ 1) :
    v (σ z)<1 :=
  (hs.small z).mpr (first_integral_odd_small q hq.1 z hsign
    ((original_regular q z).mpr ((hs z).mp hb)))

theorem retained_scale (hc : CenteredAtZero v) (hq : retainedAway q)
    (hs : supports v q σ) (ht : Six.bounded v (highCoeffs (original K σ).val)) :
    oddScale v (original K σ) < 1 := by
  let x := original K σ
  let w := origInput x.val
  let Y := AffineB.F x.val
  obtain ⟨_,sb,_,_,sg,_,_,_,_,_,sp⟩ := source_signed
  obtain ⟨_,hb,_,_,hg⟩ := Cubic.source_integral hc x ht
  have hp := (Cubic.integral_divisions (Cubic.integral_model hc x ht)).2.2.2.2.1 11
  have hrow : sendRaw (firstMap σ) sourceRows = originalRows x.val :=
    originalRows_map (firstMap σ) (physical src₁)
  have eb : σ sourceRows.b = w.b := congrArg Raw.b hrow
  have eg : σ sourceRows.G = w.g := congrArg Raw.G hrow
  have ep : σ sourceRows.P = (pOf Y (sectionT Y w)).coeff 11 := congrArg Raw.P hrow
  change max (max (v (parameter K)) (v w.b))
    (max (v w.g) (v ((pOf Y (sectionT Y w)).coeff 11))) < 1
  rw [←eb,←eg,←ep]
  exact max_lt (max_lt hc.small (strict_odd_at hq hs _ sb (by rw [eb];exact hb)))
    (max_lt (strict_odd_at hq hs _ sg (by rw [eg];exact hg))
      (strict_odd_at hq hs _ sp (by rw [ep];exact hp)))

theorem retained_linear (hc : CenteredAtZero v) (hq : retainedAway q)
    (hs : supports v q σ) (ht : Six.bounded v (highCoeffs (original K σ).val))
    (h4 : v ((AffineB.twelfth (original K σ).val).coeff 4)≤1)
    (pole : 1 < size v (origInput (original K σ).val).s (origInput (original K σ).val).r) :
    v (origInput (original K σ).val).r < 1 := by
  have hrow : sendRaw (firstMap σ) sourceRows = originalRows (original K σ).val :=
    originalRows_map (firstMap σ) (physical src₁)
  have er : σ sourceRows.r = (origInput (original K σ).val).r := congrArg Raw.r hrow
  obtain ⟨_,_,_,_,_,_,_,_,_,sr,_⟩ := source_signed
  rw [←er]
  apply strict_odd_at hq hs _ sr
  rw [er]
  exact (displacements hc _ ht h4 pole).2.1

#print axioms strict_odd_at
#print axioms retained_scale
#print axioms retained_linear
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
