import FirstPeakReduction

/-! Reduce the seven low equations before taking any residue of alpha or u.
They give the complete monomial seven-row test when the shift is integral. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open IsLocalRing Tail MF25.ReflectionSixthPacket
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 30000

variable {K : Type} [Field K] [CharZero K] {A : ValuationSubring K}
    {Y : K[X]} {w : RowInput K}

theorem trial_zero (Y : K[X]) (w : RowInput K) (hx : w.x=0) (hu : w.u=0) (i : ℕ) :
    (trial Y w 0).projected i=(secRsub Y w).coeff i := by
  have c : secC Y w=secV Y w := by
    rw [secC,cFactor,lowCorr,hx,hu,map_zero,zero_mul,add_zero,sub_zero]
  rw [trial,prefix_zero Y w hx,secRsub,coeff_sub,coeff_C_mul,c]
  rfl

namespace Model
variable (h : Model A.valuation Y w)
include h

theorem reduced_projection [Algebra ℚ A] [CharZero (ResidueField A)]
    (p t c s r : A) (hp : (p:K)=entry Y w) (ht : (t:K)=w.t) (hc : (c:K)=w.c)
    (hs : (s:K)=w.s) (hr : (r:K)=w.r)
    (i : ℕ) (hi : i=11 ∨ i=10 ∨ i=9 ∨ i=7 ∨ i=6 ∨ i=5 ∨ i=3) :
    (trial (X^32) (shadow A w w.t w.c w.s w.r) (residue A p)).projected i=0 := by
  let φ := rat A.subtype
  let ψ := rat (residue A)
  have e : (trial h.overY (h.overW t c s r) p).projected i=0 := by
    apply Subtype.ext
    change φ ((trial h.overY (h.overW t c s r) p).projected i)=φ 0
    rw [projection_map φ h.overY_top,map_zero]
    change (trial (h.overY.map A.subtype)
      (mapInput (rat A.subtype) (h.overW t c s r)) (p:K)).projected i=0
    rw [h.overY_up,h.overW_up,hp,ht,hc,hs,hr]
    exact h.actual_projection i hi
  have z := congrArg ψ e
  rw [projection_map ψ h.overY_top,map_zero] at z
  change (trial (h.overY.map (residue A))
    (mapInput (rat (residue A)) (h.overW t c s r)) (residue A p)).projected i=0 at z
  rw [h.overY_down,h.overW_down,ht,hc,hs,hr] at z
  exact z

theorem low_specialization [Algebra PencilField K] [CharZero (ResidueField A)]
    (hc : CenteredAtZero A.valuation) (ha : A.valuation w.a<1)
    (hb : A.valuation w.b<1) (ht : A.valuation w.t≤1)
    (hz : A.valuation w.c≤1) (hs : A.valuation w.s≤1) (hr : A.valuation w.r≤1) :
    Small.Rest (shadow A w w.t w.c w.s w.r) := by
  let _ : Algebra ℚ A := ringStructure hc
  let p := liftTo A (entry Y w) (h.p11 hc)
  have hp : residue A p=0 := by
    rw [residue_eq_zero_iff,A.valuation_lt_one_iff]
    exact h.prefix_small hc ha hb
  intro j hj
  have e := h.reduced_projection p (liftTo A w.t ht) (liftTo A w.c hz) (liftTo A w.s hs)
    (liftTo A w.r hr) rfl rfl rfl rfl rfl j hj
  rw [hp,trial_zero _ _ rfl rfl] at e
  exact e

#print axioms reduced_projection
#print axioms low_specialization
end Model
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
