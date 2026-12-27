import FirstPeakOcticFinite
import FirstPeakTenthTest
import FirstPeakLimits

/-! For an octic unit with a pole of the quartic, the scaled quadratic tends to zero and the linear displacement is bounded by the physical odd scale. The constant times the quadratic satisfies the sharper strict estimate. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Octic
open Tenth Direction Dilation PencilTwist
set_option maxHeartbeats 11000000
set_option maxRecDepth 64000
open Quartic
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {Y : K[X]} {w : RowInput K} {o : K}

structure Growth (A : ValuationSubring K) (Y : K[X]) (w : RowInput K) (o : K) : Prop where
  active : Active A Y w o
  ht : 1<A.valuation w.t
  quadratic : A.valuation (w.t⁻¹*w.s)<1
  linear : A.valuation (w.t⁻¹*w.r)≤A.valuation o
  product : A.valuation ((w.t⁻¹)^2*w.c*w.s)<1
  effect : A.valuation ((w.t⁻¹)^2*w.c*w.r)≤A.valuation o
  odd : A.valuation (entry Y w)<A.valuation o
  largest : A.valuation o=max (A.valuation (Y.coeff 29)) (max (A.valuation w.b) (A.valuation w.g))

theorem growth (m : Active A Y w o) (h : Model A.valuation Y w)
    (hc : CenteredAtZero A.valuation)
    (a : A.valuation w.a<1) (_b : A.valuation w.b<1) (d : w.d=1)
    (f : A.valuation w.f<1) (t : 1<A.valuation w.t) : Growth A Y w o := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  let v := A.valuation
  let z := w.t⁻¹
  have k := shifts_bound m h hc a d f
  rw [max_eq_right t.le] at k
  obtain ⟨s,r⟩ := scaled_linear m h hc t k
  have z0 : z*w.t=1 := inv_mul_cancel₀ (v.pos_iff.mp (zero_lt_one.trans t))
  have q := Wide.lens_of (w:=w) t le_rfl (max_le_iff.mp k).1 (max_le_iff.mp k).2
  have y := Wide.upper h hc q
  have hs : v (z*w.s)<1 := by
    rcases le_or_gt (v (z*w.c)) 1 with l|l
    · have r0 := Six.small_times _ q.small l
      rw [←mul_assoc,←sq] at r0
      have m0 := (Wide.thin_direction h hc q z0 r0).1
      rw [(reads.of_lt a).2,mul_zero,zero_div] at m0
      exact (red_vanish s).mp m0
    exact (red_vanish s).mp (Wide.high_constant q y
      ((h.all_integral hc).2.1 6) (h.p11 hc) l).1
  have two : v 2=1 := by simpa using hc.integer_unit 2 (by decide)
  obtain ⟨l,p,_⟩ := pivot m h hc
  refine ⟨m,t,hs,r,?_,?_,(p a).1,l⟩
  · have r0 := (reads.of_lt (r.trans_lt m.small)).2
    have e := y.ten
    rw [z0,red_one,(reads.of_lt hs).2,r0,(reads.of_lt f).2] at e
    have j := (red_vanish e.1).mp (by simpa using e.2)
    change v (2*(z*w.c)*(z*w.s))<1 at j
    rwa [show 2*(z*w.c)*(z*w.s)=2*(z^2*w.c*w.s) by ring,map_mul,two,one_mul] at j
  have z1 : v (z*w.t)≤1 := by rw [z0,map_one]
  have j := (((Tenth.top h).scaled z).products ((graded m h hc).scaled q.small.le)
    z1 s r m.small.le two).2.2
  change v (z^2*w.c*w.r)≤v o
  rw [show z^2*w.c*w.r=z*w.c*(z*w.r) by ring]
  exact j

theorem actual_growth {x : AffineB.Fiber (target K dst₁)} {ρ : K}
    (hc : CenteredAtZero A.valuation) (h : Passage A.valuation x ρ)
    (a : A.valuation (inputAt x ρ).a<1)
    (b : A.valuation (inputAt x ρ).b<1)
    (d : (inputAt x ρ).d=1)
    (f : A.valuation (inputAt x ρ).f<1)
    (g : A.valuation (inputAt x ρ).g<1)
    (t : 1<A.valuation (inputAt x ρ).t) :
    ∃ o, Growth A (targetAt x ρ) (inputAt x ρ) o := by
  obtain ⟨o,m⟩ := Tenth.choose h hc b g
  exact ⟨o,growth m (h.model hc) hc a b d f t⟩

#print axioms growth
#print axioms actual_growth
end Octic
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
