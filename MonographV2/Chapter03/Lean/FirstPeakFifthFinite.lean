import FirstPeakFinite
import FirstPeakFifthIdeal

/-! The fifth head with integral quartic forces a pole of the constant
shift. The conclusion precedes any bound on alpha or on u. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Model
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open IsLocalRing Tail
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 30000

variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K] {A : ValuationSubring K}
    {Y : K[X]} {w : RowInput K} (h : Model A.valuation Y w)
include h

theorem fifth_constant_pole (hc : CenteredAtZero A.valuation)
    (ha : A.valuation w.a<1) (hb : A.valuation w.b<1)
    (hg : A.valuation w.g=1) (ht : A.valuation w.t≤1) :
    1<A.valuation w.c := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  obtain ⟨s,r⟩ := h.low_integral hc ht (.inr (.inr hg))
  by_contra! c
  let w' := shadow A w w.t w.c w.s w.r
  have hh : Small.Rest w' := h.low_specialization hc ha hb ht c s r
  have a : w'.a=0 := (red_vanish h.a).mpr ha
  have b : w'.b=0 := (red_vanish h.b).mpr hb
  rw [←Small.recorded w' a b rfl rfl] at hh
  have g : red A w.g=0 := Small.no_fifth (Small.word w') (by change (0:ResidueField A)^(0+1)=0;simp) hh
  exact ((red_vanish h.g).mp g).ne hg

#print axioms fifth_constant_pole
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Model
