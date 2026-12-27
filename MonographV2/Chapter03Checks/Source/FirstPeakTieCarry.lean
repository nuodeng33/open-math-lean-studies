import FirstPeakTieSpecialize
import FirstPeakTieCompensate
import FirstPeakTied

/-! The products cx and c(u−2t) at a constant pole are bounded in the original field. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Tie
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} [CharZero (ResidueField A)]
    {Y : K[X]} {w : RowInput K} {b : Division (ResidueField A)}
    (h : Model A.valuation Y w) (t : Trace A (point Y w) b)
    (hc : CenteredAtZero A.valuation) (hz : 1<A.valuation w.c)
    (hs : A.valuation w.s<1) (hr : A.valuation w.r<1)

include h t
omit [Algebra PencilField K] [CharZero (ResidueField A)] in
theorem carry_x (hh : b.H≠0) :
    A.valuation (w.c*w.x)≤1 ∧ b.projected 11=red A (w.c*w.x)*b.H ∧
      b.seventh= -(red A (w.c*w.x))*b.J := by
  let d := point Y w
  obtain ⟨u,_,_,j⟩ := upper h
  have e : d.projected 11=w.c*w.x*d.H := by
    have eq : d.P=w.x*d.H := (sectionT_ok h.center w).P11
    rw [mul_assoc,←eq]
    exact u
  have k := (t.r 11).1
  rw [e,map_mul,unit_read t.h hh,mul_one] at k
  have a := (reads.of_le k).mul t.h
  rw [←e] at a
  have z := (reads.of_le k).mul t.j
  have v : d.seventh= -(w.c*w.x*d.J) := by rw [←neg_mul];exact j
  have g := z.add t.seventh
  have q : red A (w.c*w.x)*b.J+b.seventh=0 := by
    rw [←g.2,v,add_neg_cancel,red_zero]
  exact ⟨k,(t.r 11).2.symm.trans a.2,by linear_combination q⟩

include hc hz hs hr

omit [CharZero (ResidueField A)] in
theorem drift_read (hh : b.H≠0) (i : ℕ) (hi : i=6 ∨ i=5 ∨ i=3) :
    reads A (drift (point Y w) w i) (corrected b (red A (w.c*w.x)) 0 i) := by
  obtain ⟨k,u,_⟩ := carry_x h t hh
  have x : A.valuation w.x<1 := by
    rw [map_mul] at k
    by_contra! e
    exact k.not_gt (hz.trans_le (le_mul_of_one_le_right zero_le e))
  have c := (t.z i).add (reads.of_lt (negligible h hc x hs hr i hi))
  have a := (((((t.r i).sub ((t.r 10).mul ((t.v (i-2)).sub ((t.v 6).mul (t.v i))))).sub
    (t.ninth.mul (t.v (i-1)))).add ((t.r 11).mul (((t.v 5).mul (t.v i)).sub (t.v (i-3))))).add
    ((reads.of_le k).mul c))
  rw [u,add_zero] at a
  rw [show corrected b (red A (w.c*w.x)) 0 i=
    b.projected i-b.projected 10*(b.V.coeff (i-2)-b.V.coeff 6*b.V.coeff i)-
      b.ninth*b.V.coeff (i-1)+red A (w.c*w.x)*b.H*(b.V.coeff 5*b.V.coeff i-b.V.coeff (i-3))+
      red A (w.c*w.x)*first b i by rw [corrected];ring]
  exact a

theorem carry_u (tie : Tied A w) (hh : b.H≠0) (hx : A.valuation w.x≤1)
    (ht : A.valuation w.t≤1) (hu : A.valuation w.u≤1) : A.valuation (w.c*(w.u-2*w.t))≤1 := by
  let d := point Y w
  by_contra! z
  have small (i : ℕ) (hi : i=6 ∨ i=5 ∨ i=3) : A.valuation (d.L.coeff i)<1 := by
    have a := (drift_read h t hc hz hs hr hh i hi).1
    have e : A.valuation (if i=3 then w.t-w.u else 0)≤1 := by
      split
      · exact A.valuation.map_sub_le ht hu
      rw [map_zero]
      exact zero_le
    have f := A.valuation.map_add_le a (Six.times_bounded _ (t.r 11).1 e)
    have u := paired h i hi
    dsimp only at u
    rw [add_right_comm] at u
    rw [eq_neg_of_add_eq_zero_left u.symm,Valuation.map_neg,map_mul] at f
    by_contra! r
    exact f.not_gt (z.trans_le (le_mul_of_one_le_right zero_le r))
  have ok : SectionOK Y w d.T := sectionT_ok h.center w
  have e : d.L.coeff 6=w.f := ok.L6
  have f : d.L.coeff 5=w.g := ok.L5
  have l := (h.read_columns hc).2.2.1 3
  apply tie.block h hc hx ((red_vanish h.f).mpr (e ▸ small 6 (by decide)))
    ((red_vanish h.g).mpr (f ▸ small 5 (by decide)))
  have y : A.valuation (entry Y w)<1 := h.slope_p hc ht hs.le hr.le hz
  have p := l.sub (reads.of_le y.le)
  exact sub_eq_zero.mp (p.2.symm.trans ((red_vanish p.1).mpr
    (A.valuation.map_sub_lt (small 3 (by decide)) y)))

#print axioms carry_x
#print axioms drift_read
#print axioms carry_u
end Tie
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
