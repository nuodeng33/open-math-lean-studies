import FirstPeakSixSquare
import FirstPeakGrowth

/-! The large-displacement pole gives a true ratio t²/s with residue −F/3. No choice of an odd denominator is needed. -/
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
include h hc a b t
theorem sixth_above [CharZero (ResidueField A)] (large : A.valuation w.t<A.valuation w.s)
    (rr : A.valuation w.r≤A.valuation w.s) :
    let z := w.s⁻¹
    A.valuation (z*w.c)<1 ∧ A.valuation (z*w.r)<1 ∧
      reads A (z*w.t^2) (-red A w.f/3) := by
  let z := w.s⁻¹
  let d := originalDiv Y w
  have m := lens_of (t.trans large) large.le le_rfl rr
  have sn := A.valuation.pos_iff.mp (zero_lt_one.trans (t.trans large))
  have ss : z*w.s=1 := inv_mul_cancel₀ sn
  have us : A.valuation (z*w.s)=1 := by rw [ss,map_one]
  have ts : A.valuation (z*w.t)<1 := by
    rw [map_mul,show z=w.s⁻¹ from rfl,map_inv₀,inv_mul_lt_iff₀
      (A.valuation.pos_iff.mpr sn),mul_one]
    exact large
  obtain ⟨c,_,r,_⟩ := abrupt_limits h hc m ts (.inl us)
  have u := upper h hc m
  have y : A.valuation (d.V.coeff 6)≤1 := (h.all_integral hc).2.1 6
  have j := (low_constant m u y (h.p11 hc) c).1
  have ks : A.valuation (d.W.coeff 2)<1 := by
    have k : d.W.coeff 2=3*w.a-Y.coeff 30 := (actual_second_H_constant h.center w).2.2.1
    rw [k]
    apply A.valuation.map_sub_lt _ (h.small 30)
    have three : A.valuation 3=1 := by simpa using hc.integer_unit 3 (by decide)
    rw [map_mul,three,one_mul]
    exact a
  have cs : red A (z*w.c)=0 := by
    have ej : red A ((wOf Y (sectionT Y w)).coeff 2)=0 := (red_vanish ks.le).mpr ks
    rw [ss,red_one,r,(red_vanish m.t).mpr ts,ej] at j
    linear_combination j/2
  obtain ⟨k,ek,rk⟩ := divide_row h hc m c 6 (by decide)
  have hv : Centered d.V 8 := v_top h.center (section_center Y w)
  have hw : Centered d.W 4 := w_top h.center (section_center Y w)
  have e6 := (cube_slots hv hw (z*w.t) (z*w.s) (z*w.r)).2.1
  let v := shadow A w 0 0 0 0
  have av : v.a=0 := (red_vanish h.a).mpr a
  have bv : v.b=0 := (red_vanish h.b).mpr b
  rw [cs,zero_mul,add_zero,(red_vanish m.t).mpr ts,ss,red_one,r,
    monomialDiv,sixth_row v (red A (entry Y w)) av bv] at rk
  rw [e6,ss] at ek
  have key : (z*w.t^2)*(3*1-z*w.t*(d.V.coeff 6-2*d.W.coeff 2))=k := by
    apply mul_left_cancel₀ m.nz
    rw [←ek]
    ring
  have l := ((reads.of_lt ts).mul ((reads.of_le y).sub (reads.of_lt ks).twice))
  have o := reads.of_le (show A.valuation (1:K)≤1 by rw [map_one])
  have g3 := (o.twice.add o).sub l
  rw [red_one,zero_mul,sub_zero,show (2:K)*1+1=3*1 by ring,show (2:ResidueField A)*1+1=3 by ring] at g3
  have eq := unit_read g3 (by norm_num)
  have q : A.valuation (z*w.t^2)≤1 := by
    have u' := rk.1
    rw [←key,map_mul,eq,mul_one] at u'
    exact u'
  have read := (reads.of_le q).mul g3
  rw [key] at read
  exact ⟨(red_vanish c).mp cs,(red_vanish m.r).mp r,q,
    (eq_div_iff (by norm_num)).mpr (read.2.symm.trans rk.2)⟩

#print axioms sixth_above
end Wide
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
