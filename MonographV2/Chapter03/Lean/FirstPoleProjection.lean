import FirstPoleCaps
import FirstPoleLowResult

/-! When the shifts are integral the actual remainder supplies only
five coordinates. It is then possible to reconstruct Y without
prescribing a relation between the two free columns. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 20000

variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} [CharZero (ResidueField A)]
    {D : IntermediateField ℚ (ResidueField A)}

theorem five_remainder (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁))
    (v : tracked A (parameter K) D (secV (AffineB.F x.val) (origInput x.val)))
    (b : tracked A (parameter K) D (AffineB.twelfth x.val))
    (h : ∀ j, j=0 ∨ j=1 ∨ j=2 ∨ j=4 ∨ j=8 →
      view A (parameter K) (AffineB.F x.val %ₘ AffineB.twelfth x.val) j∈D) :
    tracked A (parameter K) D (AffineB.F x.val %ₘ AffineB.twelfth x.val) := by
  have y := target_grade A.valuation (A.valuation (parameter K)) hc x le_rfl
  have hb := AffineB.twelfth_top x.val
  exact cut_five (parameter_ne K) hc.small v
    ((parityGrade A.valuation (A.valuation (parameter K))).good_div_mod _ _ y b.1
      hb.monic (by rw [hb.degree])).2 (cut_original x.val) h

theorem read_closed (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) :
    let w := origInput x.val
    let Y := AffineB.F x.val
    let T := sectionT Y w
    let τ := parameter K
    tracked A τ D (vOf Y T) → tracked A τ D (wOf Y T) →
    tracked A τ D (lOf Y T) → tracked A τ D (pOf Y T) →
    known A τ D 0 w.t → known A τ D 0 w.c → known A τ D 2 w.s → known A τ D 1 w.r →
    (∀ j, j=0 ∨ j=1 ∨ j=2 ∨ j=4 ∨ j=8 → view A τ (Y%ₘAffineB.twelfth x.val) j∈D) →
    tracked A τ D Y := by
  intro w Y T τ v b l p kt kc ks kr h
  have hn : τ≠0 := parameter_ne K
  have t : tracked A τ D T := by
    have e : T=lOf Y T+vOf Y T*wOf Y T := (modByMonic_add_div _ _).symm
    rw [e]
    exact l.add hn (v.mul hn hc.small b)
  have z : tracked A τ D (AffineB.twelfth x.val) := by
    rw [←(original_factors x.val).2]
    exact tracked.dfactor hn hc.small t b kt kc ks kr
  exact tracked.remainder hn hc.small (section_center Y w) (AffineB.twelfth_top x.val)
    (v_decompose Y T) t v p z (five_remainder hc x v z h)

#print axioms five_remainder
#print axioms read_closed
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
