import FirstPeakGrowth
import FirstPeakLive

/-! The fifth head forces a nonzero second displacement and fixes the ratio of the two free shifts. -/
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
    (g : A.valuation w.g=1)
include h hc a b g

theorem unbounded_x (f : A.valuation w.f=1) : 1<A.valuation w.x := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  by_contra! hx
  have e := (h.live hc hx).N
  let u := shadow A w 0 0 0 0
  have y : u.a=0 := (red_vanish h.a).mpr a
  have z : u.b=0 := (red_vanish h.b).mpr b
  have h0 : red A (entry Y w)=0 := (red_vanish (h.p11 hc)).mpr (h.prefix_small hc a b)
  rw [h0] at e
  obtain ⟨_,j,n⟩ := Head.main u 0
  rw [n,j,y,z] at e
  have eq : u.f*u.g=0 := by linear_combination -3*e/2
  rcases mul_eq_zero.mp eq with p|p
  · exact ((red_vanish h.f).mp p).ne f
  exact ((red_vanish h.g).mp p).ne g

variable (t : 1<A.valuation w.t)
include t

theorem pairs :
    let z := w.t⁻¹
    reads A (2*(z*w.c)*(z*w.s)) (red A w.f) ∧
      reads A (2*(z*w.c)*(z*w.r)) (red A w.g) := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  obtain ⟨m,k⟩ := quartic h hc t (.inr g)
  obtain ⟨q,x,y⟩ := fifth h hc t a b g
  have s := (red_vanish m.s).mpr x
  have r := (red_vanish m.r).mpr y
  have ten := (upper h hc m).ten
  have nine := (upper h hc m).nine
  rw [k,red_one,s,r] at ten nine
  let z := w.t⁻¹
  let j := (vOf Y (sectionT Y w)).coeff 6
  have v : A.valuation j≤1 := (h.all_integral hc).2.1 6
  have e := nine.add (reads.of_lt (Six.small_times _ q (Six.times_bounded _ v (h.p11 hc))))
  have h' : (z*w.c)*(2*(z*w.r)-z*j*entry Y w)+z^2*w.c*(j*entry Y w)=2*(z*w.c)*(z*w.r) :=
    by ring
  change reads A ((z*w.c)*(2*(z*w.r)-z*j*entry Y w)+z^2*w.c*(j*entry Y w)) _ at e
  rw [h'] at e
  simpa using And.intro ten e

theorem direction :
    let z := w.t⁻¹
    let q := z^2*w.c
    let r := z*w.r
    1<A.valuation (z*w.c) ∧ w.r≠0 ∧ w.c≠0 ∧
    A.valuation (q*r)=A.valuation z ∧
    reads A (w.s/w.r) (red A w.f/red A w.g) := by
  let z := w.t⁻¹
  obtain ⟨ten,nine⟩ := pairs h hc a b g t
  have g' : red A w.g≠0 := fun u => ((red_vanish h.g).mp u).ne g
  have k := unit_read nine g'
  have k' : A.valuation (2*(z*w.c)*(z*w.r))=1 := k
  have two : A.valuation 2=1 := by simpa using hc.integer_unit 2 (by decide)
  rw [map_mul,map_mul,two,one_mul] at k
  have u : 1<A.valuation (z*w.c) := by
    by_contra! e
    exact (not_lt_of_ge k.ge) ((mul_le_of_le_one_left zero_le e).trans_lt (fifth h hc t a b g).2.2)
  have nr : w.r≠0 := by
    intro e
    rw [e,mul_zero,map_zero,mul_zero] at k
    exact zero_ne_one k
  have nc : w.c≠0 := by intro e;rw [e,mul_zero,map_zero] at u;exact not_lt_of_ge zero_le u
  refine ⟨u,nr,nc,?_,?_⟩
  · rw [show z^2*w.c*(z*w.r)=z*(z*w.c*(z*w.r)) by ring,map_mul,show A.valuation (z*w.c*(z*w.r))=1 by
        rw [map_mul];exact k,mul_one]
  let D := 2*(z*w.c)*(z*w.r)
  have big : A.valuation D=1 := k'
  have eq : w.s/w.r*D=2*(z*w.c)*(z*w.s) := by unfold D;field_simp
  have bd := ten.1
  rw [←eq,map_mul,big,mul_one] at bd
  have v := (reads.of_le bd).mul nine
  rw [eq] at v
  exact ⟨bd,(eq_div_iff g').mpr (v.2.symm.trans ten.2)⟩

#print axioms unbounded_x
#print axioms pairs
#print axioms direction
end Wide
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
