import FirstPeakTiedScale
import FirstPeakGrowth

/-! On the tied chart, the quartic and both independent shifts are integral, as are both quotient variables. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Wide
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {Y : K[X]} {w : RowInput K} (h : Model A.valuation Y w)
    (hc : CenteredAtZero A.valuation) (tied : Tied A w)
include h hc tied

theorem tied_quartic (hx : A.valuation w.x≤1) : A.valuation w.t≤1 := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  by_contra! e
  let z := w.t⁻¹
  have b : A.valuation w.b=1 := unit_read (reads.of_le h.b) tied.2.1
  obtain ⟨m,t⟩ := quartic h hc e (.inl b)
  have c : 1<A.valuation (z*w.c) := by
    by_contra! l
    have q : A.valuation (z^2*w.c)<1 := by
      rw [sq,mul_assoc]
      exact Six.small_times _ m.small l
    obtain ⟨s,r⟩ := thin_direction h hc m t q
    have v := (low_constant m (upper h hc m) ((h.all_integral hc).2.1 6)
      (h.p11 hc) l).2.2
    rw [s,r,tied.1] at v
    exact mul_ne_zero (by norm_num) (div_ne_zero
      (mul_ne_zero (by norm_num) tied.2.1) (by norm_num)) v
  obtain ⟨s,r,p⟩ := high_constant m (upper h hc m) ((h.all_integral hc).2.1 6)
    (h.p11 hc) c
  have q : 1≤A.valuation (z^2*w.c) := by
    by_contra! f
    have vs := (thin_direction h hc m t f).1
    rw [tied.1,s] at vs
    norm_num at vs
  have hp : red A (entry Y w)=0 := by
    apply (red_vanish (h.p11 hc)).mpr
    rw [map_mul] at p
    exact (le_mul_of_one_le_left zero_le q).trans_lt p
  have j := tied_seven h hc tied m t s r p
  dsimp only [monomialDiv] at j
  rw [hp] at j
  let y := shadow A w 0 0 0 0
  obtain ⟨f,g,l⟩ := tied_rows y (red A ((z^2*w.c)⁻¹)) tied.1 tied.2.1 (by
    intro d i hi
    have e' := thick_cube h hc m q i (by omega)
    dsimp only [monomialDiv] at e'
    rw [t,red_one,s,r,hp] at e'
    exact e') j
  apply tied.block h hc hx f g
  dsimp only
  rw [hp]
  exact l

theorem tied_bounds (ha : w.a=1) (hb : A.valuation w.b=1) :
    A.valuation w.x≤1 ∧ A.valuation w.t≤1 ∧ A.valuation w.s≤1 ∧
    A.valuation w.r≤1 ∧ A.valuation w.u≤1 := by
  have x := h.tied_x hc ha hb
  have t := tied_quartic h hc tied x
  obtain ⟨s,r⟩ := h.low_integral hc t (.inl hb)
  exact ⟨x,t,s,r,tied.u h hc x s r⟩

#print axioms tied_quartic
#print axioms tied_bounds
end Wide
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
