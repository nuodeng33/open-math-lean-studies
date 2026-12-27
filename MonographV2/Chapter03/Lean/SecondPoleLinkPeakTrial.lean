import FirstPeakTransport
import SecondOriginalUSlope
import SecondOriginalHighQuadratic

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
open MF25.ReflectionSixthPacket.Dilation
open MultiplicationBudget.BReflection.GeometricMass
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 19000

open MF25.ReflectionSixthPacket.Source MultiplicationBudget.BReflection.GeometricMass.Peak
variable {R : Type} [CommRing R] [Algebra ℚ R]

/-- High entry and two auxiliary quotient coordinates. Only the
leading entry survives projection to the eleven-variable division. -/
def peakEntry (Y : R[X]) (w : RowInput R) := w.x*hOf Y (sectionT Y w)
def peakStub (w : RowInput R) : RowInput R := ⟨w.a,w.b,w.d,w.f,w.g,0,w.t,0,w.c,w.s,w.r⟩
def peakDivision (Y : R[X]) (w : RowInput R) := input Y (sectionT Y w) w (peakEntry Y w)

variable [Nontrivial R] {Y : R[X]} {w : RowInput R}

theorem peak_trial (hy : Centered Y 32) (w : RowInput R) :
    trial Y (peakStub w) (peakEntry Y w)=peakDivision Y w := by
  have h : prefixT Y (peakStub w) (peakEntry Y w)=sectionT Y w := by
    rw [peakEntry,section_h hy]
    exact recovers_section Y w
  rw [trial,h]
  rfl

theorem peak_forced_entry (hy : Centered Y 32) (w : RowInput R) :
    peakEntry Y w=(pOf Y (sectionT Y w)).coeff 11 := (sectionT_ok hy w).P11.symm

omit [Nontrivial R] in
theorem peak_projection_eq (Y : R[X]) (w : RowInput R) (i : ℕ) (hi : 4 < i ∨ i=3) :
    (peakDivision Y w).projected i=(secRsub Y w).coeff i := by
  change (secR Y w).coeff i - (secR Y w).coeff 8*(secV Y w).coeff i=_
  have vanish : (lowCorr (secV Y w) (secW Y w) w.x w.u).coeff i=0 :=
    hi.elim (coeff_eq_zero_above (lowCorr_bound ..)) (fun e=>e.symm ▸ lowCorr_prev ..)
  rw [secRsub,coeff_sub,coeff_C_mul,secBeta,secC,cFactor,coeff_sub,vanish,sub_zero]

omit [Nontrivial R] in
theorem peak_projected (h : rows Y w=0) (i : ℕ)
    (hi : i=11 ∨ i=10 ∨ i=9 ∨ i=7 ∨ i=6 ∨ i=5 ∨ i=3) :
    (peakDivision Y w).projected i=0 := by
  rw [peak_projection_eq Y w i (by omega)]
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact congrFun h 4
  · exact congrFun h 5
  · exact congrFun h 6
  · exact congrFun h 7
  · exact congrFun h 8
  · exact congrFun h 9
  exact congrFun h 10

theorem peak_seventh (hy : Centered Y 32) (h : rows Y w=0) :
    (peakDivision Y w).N=w.x*(peakDivision Y w).J := by
  have e := high_eq_seven hy w
  dsimp only at e
  rw [show (secS Y w).coeff 7=0 from congrFun h 0] at e
  change (secV Y w).coeff 4*(w.x*hOf Y (sectionT Y w))-
    (pOf Y (sectionT Y w)).coeff 7=
    w.x*((lOf Y (sectionT Y w)).coeff 3-(secW Y w).coeff 2*w.g-(secW Y w).coeff 1*w.f)
  linear_combination e

omit [Nontrivial R] [Algebra ℚ R] in
theorem peak_reverse_scalar (x e a b c d : R) (he : e*x=1) :
    e^3*a+e^2*b+e*c+d=e^3*(a+x*b+x^2*c+x^3*d) := by
  linear_combination -(e^2*b+e*c*(e*x+1)+d*((e*x)^2+e*x+1))*he

theorem peak_reverse (hy : Centered Y 32) (w : RowInput R) {e : R} (he : e*w.x=1)
    (i : ℕ) (hi : 4 < i ∨ i=3) :
    (peakDivision Y w).rev e i=e^3*(secS Y {w with u:=0}).coeff i := by
  let Q := secQuot Y w
  let V := secV Y w
  let U := wbar V (secW Y w)
  have hq : Q.natDegree≤20 := by
    have hd := secD_center hy w
    unfold Q secQuot
    rw [natDegree_divByMonic _ hd.monic,hy.degree,hd.degree]
  have hv : Centered V 8 := v_top hy (section_center Y w)
  have hu : Centered U 4 := wbar_top _ _
  have hc : secC Y {w with u:=0}=V-C w.x*U := by
    change V-(C w.x*U+C 0)=_
    rw [map_zero,add_zero]
  rw [secS,hc,show secQuot Y {w with u:=0}=Q from rfl,variable_octic_high hq hv hu w.x i hi]
  exact peak_reverse_scalar w.x e _ _ _ _ he

omit [Nontrivial R] [Algebra ℚ R] in
theorem peak_reverse_cancel (a b r s u e : R)
    (hr : 0=r+b*u) (hs : 0=s+a*u) :
    a*(e^3*r)-b*(e^3*s)=0 := by
  linear_combination -a*e^3*hr+b*e^3*hs

/-- The reciprocal equations hold even for the original square-zero
column, since the cancellation only requires a chosen inverse for x. -/
theorem peak_polar_vector (hy : Centered Y 32) (h : rows Y w=0) {e : R} (he : e*w.x=1) :
    (peakDivision Y w).vector e=0 := by
  let d := peakDivision Y w
  have low := peak_projected h
  have slots := u_displacement_slots hy w
  dsimp only at slots
  rw [show (secS Y w).coeff 6=0 from congrFun h 1,
    show (secS Y w).coeff 5=0 from congrFun h 2,
    show (secS Y w).coeff 3=0 from congrFun h 3] at slots
  apply (Division.vector_iff _ _).mpr
  refine ⟨?_,?_,?_,?_,low 11 (by decide),low 10 (by decide),low 9 (by decide),
    low 7 (by decide),low 6 (by decide),low 5 (by decide),low 3 (by decide)⟩
  · change d.H-e*(w.x*d.H)=0
    rw [←mul_assoc,he,one_mul,sub_self]
  · rw [peak_seventh hy h,←mul_assoc,he,one_mul,sub_self]
  · rw [peak_reverse hy w he 5 (by decide),peak_reverse hy w he 6 (by decide)]
    exact peak_reverse_cancel _ _ _ _ _ _ slots.2.1 slots.1
  rw [peak_reverse hy w he 3 (by decide),peak_reverse hy w he 6 (by decide)]
  exact peak_reverse_cancel _ _ _ _ _ _ slots.2.2 slots.1

#print axioms peakEntry
#print axioms peakStub
#print axioms peakDivision
#print axioms peak_trial
#print axioms peak_forced_entry
#print axioms peak_projection_eq
#print axioms peak_projected
#print axioms peak_seventh
#print axioms peak_reverse_scalar
#print axioms peak_reverse
#print axioms peak_reverse_cancel
#print axioms peak_polar_vector
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
