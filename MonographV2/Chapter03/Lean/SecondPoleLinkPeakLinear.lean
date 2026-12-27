import FirstPeakModel
import FirstPoleBase
import BRowNaturalFull
import SecondPoleLinkRows
import SecondFiniteScaleLift

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
open MF25.ReflectionSixthPacket.Dilation
open MultiplicationBudget.BReflection.GeometricMass
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 19000


/-- Deficiency weights for the four upper rows and seven lower rows. -/
def peakWeight : Fin 11→ℕ := ![13,14,15,17,21,22,23,25,26,27,29]

def peakLabels {R : Type} [CommRing R] (r : R) (y : Fin 31→R) (j : Fin 31) :=
  r^(32-j.val)*y j

def peakInput {R : Type} [CommRing R] (r : R) (w : RowInput R) : RowInput R :=
  ⟨r^2*w.a,r^3*w.b,r^4*w.d,r^6*w.f,r^7*w.g,r^4*w.x,r^8*w.t,
    r^8*w.u,r^12*w.c,r^10*w.s,r^11*w.r⟩

def peakFwd {R S : Type} (f : R→S) (w : RowInput R) : RowInput S :=
  ⟨f w.a,f w.b,f w.d,f w.f,f w.g,f w.x,f w.t,f w.u,f w.c,f w.s,f w.r⟩

section
variable {R S : Type} [CommRing R] [CommRing S] [Nontrivial R]
  [Algebra ℚ R] [Algebra ℚ S]

theorem peak_rows_map (f : R→+*S) (y : Fin 31→R) (w : RowInput R) (j : Fin 11) :
    f (rows (NormalB.target y) w j)=rows (NormalB.target (f ∘ y)) (peakFwd f w) j := by
  have h := congrFun (rows_map (GeometricMass.rat f) (NormalB.target_top y) w) j
  change f (rows (NormalB.target y) w j)=rows ((NormalB.target y).map f) (peakFwd f w) j at h
  rwa [NormalB.target_map] at h

omit [Nontrivial R] [Algebra ℚ R] [Algebra ℚ S] in
theorem peak_labels_map (f : R→+*S) (r : R) (y : Fin 31→R) :
    f ∘ peakLabels r y=peakLabels (f r) (f ∘ y) := by
  funext j
  simp only [Function.comp_apply,peakLabels,map_mul,map_pow]

omit [Nontrivial R] [Algebra ℚ R] [Algebra ℚ S] in
theorem peak_input_map (f : R→+*S) (r : R) (w : RowInput R) :
    peakFwd f (peakInput r w)=peakInput (f r) (peakFwd f w) := by
  simp only [peakFwd,peakInput,map_mul,map_pow]

theorem peak_rows_scaled_map (f : R→+*S) (r : R) (y : Fin 31→R) (w : RowInput R)
    (j : Fin 11) :
    f (rows (NormalB.target (peakLabels r y)) (peakInput r w) j)=
      rows (NormalB.target (peakLabels (f r) (f ∘ y))) (peakInput (f r) (peakFwd f w)) j := by
  rw [peak_rows_map,peak_labels_map,peak_input_map]

end

variable {K : Type} [Field K] [CharZero K]

theorem peak_target_coeff {T : Type} [CommRing T] (y : Fin 31→T) (j : Fin 31) : (NormalB.target y).coeff j.val=y j := by
  rw [NormalB.target,coeff_add,coeff_X_pow,ite_eq_right (by omega : j.val≠32),zero_add]
  exact NormalB.series_get y j

omit [CharZero K] in
theorem peak_target_scale (r : K) (hr : r≠0) (y : Fin 31→K) :
    NormalB.target (peakLabels r y)=scale r 32 (NormalB.target y) := by
  have ha := NormalB.target_top (peakLabels r y)
  have hb : Centered (scale r 32 (NormalB.target y)) 32 := centered hr (NormalB.target_top y) (by decide)
  ext j
  by_cases h : j<31
  · let i : Fin 31 := ⟨j,h⟩
    change (NormalB.target (peakLabels r y)).coeff i.val=
      (scale r 32 (NormalB.target y)).coeff i.val
    rw [peak_target_coeff,exact_slot hr 32 i.val (by omega),peak_target_coeff]
    rfl
  rcases lt_trichotomy j 32 with h'|rfl|h'
  · rw [show j=32-1 by omega,ha.prev (by decide),hb.prev (by decide)]
  · rw [ha.top,hb.top]
  rw [coeff_eq_zero_of_natDegree_lt (ha.degree.trans_lt h'),
    coeff_eq_zero_of_natDegree_lt (hb.degree.trans_lt h')]

theorem peak_field_rows (r : K) (hr : r≠0) (y : Fin 31→K) (w : RowInput K) (j : Fin 11) :
    rows (NormalB.target (peakLabels r y)) (peakInput r w) j=
      r^(peakWeight j)*rows (NormalB.target y) w j := by
  rw [peak_target_scale r hr]
  let Y := NormalB.target y
  have hy : Centered Y 32 := NormalB.target_top y
  have high (i : ℕ) (hi : i≤20) :
      (secS (scale r 32 Y) (Peak.dilate r w)).coeff i=r^(20-i)*(secS Y w).coeff i := by
    rw [Peak.S_dilates hr hy,exact_slot hr _ _ hi]
  have low (i : ℕ) (hi : i≤32) :
      (secRsub (scale r 32 Y) (Peak.dilate r w)).coeff i=r^(32-i)*(secRsub Y w).coeff i := by
    rw [Peak.Rsub_dilates hr hy,exact_slot hr _ _ hi]
  fin_cases j
  · exact high 7 (by decide)
  · exact high 6 (by decide)
  · exact high 5 (by decide)
  · exact high 3 (by decide)
  · exact low 11 (by decide)
  · exact low 10 (by decide)
  · exact low 9 (by decide)
  · exact low 7 (by decide)
  · exact low 6 (by decide)
  · exact low 5 (by decide)
  · exact low 3 (by decide)

#print axioms peakWeight
#print axioms peakLabels
#print axioms peakInput
#print axioms peakFwd
#print axioms peak_rows_map
#print axioms peak_labels_map
#print axioms peak_input_map
#print axioms peak_rows_scaled_map
#print axioms peak_target_coeff
#print axioms peak_target_scale
#print axioms peak_field_rows
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
open MF25.ReflectionSixthPacket.Dilation
open MultiplicationBudget.BReflection.GeometricMass
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 19000

variable {K : Type} [Field K] [CharZero K]

theorem peak_polynomial_rows (r : K) (hr : r≠0)
    (y : Fin 31→K[X]) (w : RowInput K[X]) (j : Fin 11) :
    rows (NormalB.target (peakLabels (C r) y)) (peakInput (C r) w) j=
      (C r)^(peakWeight j)*rows (NormalB.target y) w j := by
  apply Polynomial.funext
  intro t
  change evalRingHom t (rows (NormalB.target (peakLabels (C r) y)) (peakInput (C r) w) j)=
    evalRingHom t ((C r)^(peakWeight j)*rows (NormalB.target y) w j)
  rw [peak_rows_scaled_map,map_mul,map_pow,show evalRingHom t (C r)=r from eval_C,
    peak_rows_map,peak_field_rows r hr]

def peakLift (u : DualNumber K) : K[X] := C u.fst+C u.snd*X

omit [CharZero K] in
theorem peak_lift (u : DualNumber K) : finiteScaleJet (RingHom.id K) (peakLift u)=u := by
  rw [peakLift,map_add,finiteScaleJet_C,finiteScaleJet_CX]
  apply TrivSqZeroExt.ext
  · change u.fst+0=u.fst
    exact add_zero _
  change 0+u.snd=u.snd
  exact zero_add _

omit [CharZero K] in
theorem peak_fwd_lift (w : RowInput (DualNumber K)) :
    peakFwd (finiteScaleJet (RingHom.id K)) (peakFwd peakLift w)=w := by
  cases w
  simp only [peakFwd,peak_lift]

local instance localPeakRat : Algebra ℚ (DualNumber K) := secondDualRatAlgebra K

/-- The dilation equation holds on the full square-zero direction.
Use the scalar identity on polynomials in an auxiliary variable, then
project to its zeroth and first coefficients. -/
theorem peak_dual_rows (r : K) (hr : r≠0)
    (y : Fin 31→DualNumber K) (w : RowInput (DualNumber K)) (j : Fin 11) :
    let t : DualNumber K := ⟨r,0⟩
    rows (NormalB.target (peakLabels t y)) (peakInput t w) j=
      t^(peakWeight j)*rows (NormalB.target y) w j := by
  let f := finiteScaleJet (RingHom.id K)
  have hy : f ∘ (peakLift ∘ y)=y := funext fun j=>peak_lift (y j)
  have hw : peakFwd f (peakFwd peakLift w)=w := peak_fwd_lift w
  have ht : f (C r)=(⟨r,0⟩:DualNumber K) := finiteScaleJet_C (RingHom.id K) r
  have H := congrArg f (peak_polynomial_rows r hr (peakLift ∘ y) (peakFwd peakLift w) j)
  rw [peak_rows_scaled_map,map_mul,map_pow,peak_rows_map,hy,hw,ht] at H
  exact H

theorem peak_dual_vanish (r : K) (hr : r≠0) (y : Fin 31→DualNumber K)
    (w : RowInput (DualNumber K)) (hw : rows (NormalB.target y) w=0) :
    let t : DualNumber K := ⟨r,0⟩
    rows (NormalB.target (peakLabels t y)) (peakInput t w)=0 := by
  funext j
  have h := peak_dual_rows r hr y w j
  dsimp only at h
  rw [hw,Pi.zero_apply,mul_zero] at h
  exact h

#print axioms peak_polynomial_rows
#print axioms peakLift
#print axioms peak_lift
#print axioms peak_fwd_lift
#print axioms peak_dual_rows
#print axioms peak_dual_vanish
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
