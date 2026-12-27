import FirstPeakGrowth

/-! On the sixth chart the quartic-dominated pole forces a nonzero larger displacement, a nonzero constant and the exact multiplicative balance of their norms. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Wide
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {Y : K[X]} {w : RowInput K}
    (h : Model A.valuation Y w) (hc : CenteredAtZero A.valuation)
    (a : A.valuation w.a<1) (b : A.valuation w.b<1)
    (f : A.valuation w.f=1) (g : A.valuation w.g<1) (t : 1<A.valuation w.t)

include h hc a b f t

theorem sixth_thin (m : Lens A w w.t⁻¹) :
    let z := w.t⁻¹
    A.valuation (z^2*w.c)<1 ∧ A.valuation (z*w.s)<1 ∧ A.valuation (z*w.r)<1 := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  let z := w.t⁻¹
  have et : z*w.t=1 := inv_mul_cancel₀ (A.valuation.pos_iff.mp (zero_lt_one.trans t))
  have q : A.valuation (z^2*w.c)<1 := by
    by_contra! c
    have k : 1<A.valuation (z*w.c) := by
      by_contra! d
      apply c.not_gt
      rw [sq,mul_assoc]
      exact Six.small_times _ m.small d
    obtain ⟨s,r,_⟩ := high_constant m (upper h hc m) ((h.all_integral hc).2.1 6)
      (h.p11 hc) k
    let y := shadow A w 0 0 0 0
    let p := red A (entry Y w)
    have yl : y.a=0 := (red_vanish h.a).mpr a
    have e := thick_cube h hc m c 6 (by decide)
    dsimp only [monomialDiv] at e
    have j := zone y p
    obtain ⟨_,u,_,_⟩ := cube_slots j.octic j.fourth 1 0 0
    obtain ⟨i,_,l,_⟩ := Head.edges y p
    rw [et,red_one,s,r,u,(plain j).1,i,l,yl] at e
    change _= -2*red A w.f at e
    exact ((red_vanish h.f).mp (by linear_combination e/2)).ne f
  obtain ⟨s,r⟩ := thin_direction h hc m et q
  rw [(red_vanish h.a).mpr a,mul_zero,zero_div] at s
  rw [(red_vanish h.b).mpr b,mul_zero,zero_div] at r
  exact ⟨q,(red_vanish m.s).mp s,(red_vanish m.r).mp r⟩

include g in
theorem sixth_pairs (m : Lens A w w.t⁻¹) :
    let z := w.t⁻¹
    reads A (2*(z*w.c)*(z*w.s)) (red A w.f) ∧ reads A (2*(z*w.c)*(z*w.r)) 0 := by
  have et : w.t⁻¹*w.t=1 := inv_mul_cancel₀ (A.valuation.pos_iff.mp (zero_lt_one.trans t))
  obtain ⟨q,x,y⟩ := sixth_thin h hc a b f t m
  have s := (red_vanish m.s).mpr x
  have r := (red_vanish m.r).mpr y
  have ten := (upper h hc m).ten
  have nine := (upper h hc m).nine
  rw [et,red_one,s,r] at ten nine
  rw [(red_vanish h.g).mpr g] at nine
  let z := w.t⁻¹
  let j := (vOf Y (sectionT Y w)).coeff 6
  have v : A.valuation j≤1 := (h.all_integral hc).2.1 6
  have e := nine.add (reads.of_lt (Six.small_times _ q (Six.times_bounded _ v (h.p11 hc))))
  have e' : (z*w.c)*(2*(z*w.r)-z*j*entry Y w)+z^2*w.c*(j*entry Y w)=2*(z*w.c)*(z*w.r) :=
    by ring
  change reads A ((z*w.c)*(2*(z*w.r)-z*j*entry Y w)+z^2*w.c*(j*entry Y w)) _ at e
  rw [e'] at e
  simpa using And.intro ten e

#print axioms sixth_thin
#print axioms sixth_pairs
end Wide
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
