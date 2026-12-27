import SecondPoleLinkPeakPolarCubic
import SecondPoleLinkPeakTrial
import FirstPeakPoleLayerFrame
import SecondOriginalShiftRows
import FirstPeakPoleLayerResponse
import SecondFiniteScaleLift
import SecondPoleLinkRows
import FirstPeakPoleLayerObservation

/- Work with the actual ring-valued input. No valuation on the
square-zero algebra or nonvanishing odd displacement is required. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.PolarFinite
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
open MF25.ReflectionSixthPacket.Source
noncomputable section
set_option maxHeartbeats 1550000
set_option maxRecDepth 14500
open MultiplicationBudget.BReflection.GeometricMass.Peak (coefficient)
open MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer (point)
variable {K : Type} [CommRing K] [Nontrivial K] [Algebra ℚ K]
    {Y : K[X]} {w : RowInput K}

theorem main_value (hy : Centered Y 32) (w : RowInput K) (c : K) :
    let T := sectionT Y w
    let W := wOf Y T
    main T (vOf Y T) W (lOf Y T) (pOf Y T) (Y%ₘT) w.t c w.s w.r =
      Y%ₘdFactor T W w.t c w.s w.r := by
  let T := sectionT Y w
  have ok : SectionOK Y w T := sectionT_ok hy w
  have h9 : (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11 := by
    rw [ok.P9,ok.P11,mul_assoc]
  exact (three_low_slots hy ok.cent ok.L7 ok.P10 h9 w.t c w.s w.r).2.2.2.symm

def first (d : Division K) (i : ℕ) :=
  (shiftR1 (d.Y/ₘd.T) d.V (wbar d.V d.W)).coeff i

variable (hy : Centered Y 32) (h : rows Y w=0)
include hy h

theorem affine (i : ℕ) (hi : i=11 ∨ i=10 ∨ i=9 ∨ i=7 ∨ i=6 ∨ i=5 ∨ i=3) :
    let d := point Y w
    0=d.projected i+w.c*(coefficient d i+(if i=3 then w.t*(pOf Y (sectionT Y w)).coeff 11 else 0)) := by
  let T := sectionT Y w
  let V := vOf Y T
  let W := wOf Y T
  let L := lOf Y T
  let P := pOf Y T
  have ok : SectionOK Y w T := sectionT_ok hy w
  have hv : Centered V 8 := v_top hy ok.cent
  have hw : Centered W 4 := w_top hy ok.cent
  have hl : L.natDegree≤6 :=
    degree_drop_of_coeff (show L.natDegree ≤ 7 from Nat.le_of_lt_succ (l_bound hy ok.cent))
      ok.L7 (by decide)
  have eq : sweep V i (main T V W L P (Y%ₘT) w.t w.c w.s w.r)=
      sweep V i (main T V W L P (Y%ₘT) w.t 0 w.s w.r)+w.c*
        (sweep V i (delta V L P w.t w.s w.r)+(if i=3 then w.t*P.coeff 11 else 0)) := by
    by_cases e : i=3
    · subst i
      rw [ite_eq_left rfl]
      exact main_cut_three _ _ _ _ _ _ _ hv hw
    rw [ite_eq_right e,add_zero]
    exact main_cut _ _ _ _ _ _ _ _ (by omega) hv hw
  have val (c : K) :
      main T V W L P (Y%ₘT) w.t c w.s w.r = Y%ₘdFactor T W w.t c w.s w.r :=
    main_value hy w c
  have z : sweep V i (Y%ₘdFactor T W w.t w.c w.s w.r)=0 := peak_projected h i hi
  rw [val,val,z,delta_cut _ _ _ _ _ (by omega) hv hl] at eq
  exact eq

theorem upper :
    let d := point Y w
    d.projected 11=w.c*d.P ∧
    d.projected 10= -(2*(w.c*w.s)) ∧
    d.ninth= -(2*(w.c*w.r)) ∧
    d.seventh= -(w.c*w.x)*d.J := by
  let d := point Y w
  let P := pOf d.Y d.T
  have ok : SectionOK Y w d.T := sectionT_ok hy w
  have hv : Centered d.V 8 := v_top hy ok.cent
  have l : d.L.natDegree≤6 := degree_drop_of_coeff
    (Nat.le_of_lt_succ (show d.L.natDegree<8 from l_bound hy ok.cent)) ok.L7 (by decide)
  have l7 : d.L.coeff 7=0 := ok.L7
  have v7 : d.V.coeff 7=0 := hv.prev (by decide)
  have p10 : P.coeff 10=0 := ok.P10
  have p9 : P.coeff 9=d.V.coeff 6*P.coeff 11 := by
    rw [show P.coeff 9=_ from ok.P9,show P.coeff 11=_ from ok.P11,mul_assoc]
    rfl
  have eq (i : ℕ) (hi : i=11 ∨ i=10 ∨ i=9 ∨ i=7) :
      0=d.projected i+w.c*(2*(w.s*d.V.coeff (i-2)+w.r*d.V.coeff (i-1))-
        P.coeff i-2*w.t*d.L.coeff i-(2*w.s*d.V.coeff 6-P.coeff 8)*d.V.coeff i) := by
    have e := affine hy h i (by omega)
    dsimp only at e
    rw [ite_eq_right (by omega),add_zero] at e
    exact e
  have a := eq 11 (by decide)
  have b := eq 10 (by decide)
  have c := eq 9 (by decide)
  have g := eq 7 (by decide)
  simp only [Nat.reduceSub,hv.top,v7,p10,p9,l7,
    coeff_eq_zero_above hv.degree.le (by decide : 8<9),
    coeff_eq_zero_above hv.degree.le (by decide : 8<10),
    coeff_eq_zero_above hv.degree.le (by decide : 8<11),
    coeff_eq_zero_above l (by decide : 6<9),coeff_eq_zero_above l (by decide : 6<10),
    coeff_eq_zero_above l (by decide : 6<11),mul_zero,mul_one,sub_zero,add_zero,
    zero_add,zero_sub] at a b c g
  have j : w.x*d.J-(d.V.coeff 4*P.coeff 11-P.coeff 7)=0 :=
    by
      rw [show P.coeff 11=w.x*d.H from ok.P11]
      exact sub_eq_zero.mpr (peak_seventh hy h).symm
  have q11 : d.projected 11=w.c*P.coeff 11 := by linear_combination -a
  have q10 : d.projected 10= -(2*(w.c*w.s)) := by linear_combination -b
  have q9 : d.ninth= -(2*(w.c*w.r)) := by
    rw [Division.ninth,Division.A,q11]
    linear_combination -c
  refine ⟨q11,q10,q9,?_⟩
  change d.seventh= -(w.c*w.x)*d.J
  rw [Division.seventh,Division.A,Division.B,q9,q10,q11]
  linear_combination -g+w.c*j

def excess (d : Division K) (w : RowInput K) (i : ℕ) :=
  let Q := d.Y/ₘd.T
  let U := wbar d.V d.W
  w.x*((shiftR2 Q d.V U).coeff i+w.x*(shiftR3 Q d.V U).coeff i)-shiftLin w.s w.r U i

def drift (d : Division K) (w : RowInput K) (i : ℕ) :=
  d.projected i-d.projected 10*(d.V.coeff (i-2)-d.V.coeff 6*d.V.coeff i)-
    d.ninth*d.V.coeff (i-1)+d.projected 11*(d.V.coeff 5*d.V.coeff i-d.V.coeff (i-3))+
    w.c*w.x*(first d i+excess d w i)

theorem paired (i : ℕ) (hi : i=6 ∨ i=5 ∨ i=3) :
    let d := point Y w
    0=drift d w i+w.c*(w.u-2*w.t)*d.L.coeff i+
      d.projected 11*(if i=3 then w.t-w.u else 0) := by
  let d := point Y w
  let P := pOf d.Y d.T
  let Q := d.Y/ₘd.T
  let U := wbar d.V d.W
  have ok : SectionOK Y w d.T := sectionT_ok hy w
  have h9 : P.coeff 9=d.V.coeff 6*P.coeff 11 := by
    rw [show P.coeff 9=_ from ok.P9,show P.coeff 11=_ from ok.P11,mul_assoc]
    rfl
  have a : 0=d.projected i+w.c*((2*(w.s*d.V.coeff (i-2)+w.r*d.V.coeff (i-1))-
      P.coeff i-2*w.t*d.L.coeff i-(2*w.s*d.V.coeff 6-P.coeff 8)*d.V.coeff i)+
      (if i=3 then w.t*P.coeff 11 else 0)) := affine hy h i (by omega)
  have b : 0=(shiftR0 Q d.V).coeff i+w.x*first d i+
      w.x^2*(shiftR2 Q d.V U).coeff i+w.x^3*(shiftR3 Q d.V U).coeff i+
      (d.L.coeff i-(if i=3 then P.coeff 11 else 0))*w.u-w.x*shiftLin w.s w.r U i :=
    cubic_row hy w h i hi
  have e : (shiftR0 Q d.V).coeff i=
      P.coeff i-(P.coeff 11*d.V.coeff (i-3)+(P.coeff 8-P.coeff 11*d.V.coeff 5)*d.V.coeff i) :=
    slot_R0 hy ok.cent ok.P10 h9 i (by omega)
  rw [e] at b
  obtain ⟨e11,e10,e9,_⟩ := upper hy h
  change d.projected 11=w.c*P.coeff 11 at e11
  change d.projected 10= -(2*(w.c*w.s)) at e10
  change d.ninth= -(2*(w.c*w.r)) at e9
  change 0=drift d w i+w.c*(w.u-2*w.t)*d.L.coeff i+
      d.projected 11*(if i=3 then w.t-w.u else 0)
  rw [drift,e10,e9,e11,excess]
  dsimp only [Q,U] at b ⊢
  by_cases i3 : i=3
  · rw [ite_eq_left i3] at a b ⊢
    linear_combination a+w.c*b
  rw [ite_eq_right i3] at a b ⊢
  linear_combination a+w.c*b

#print axioms main_value
#print axioms first
#print axioms affine
#print axioms upper
#print axioms excess
#print axioms drift
#print axioms paired
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.PolarFinite

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.PolarFinite
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
open MF25.ReflectionSixthPacket.Source
noncomputable section
set_option maxHeartbeats 1550000
set_option maxRecDepth 14500
open MultiplicationBudget.BReflection.GeometricMass.Peak (coefficient)
open MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer
open MultiplicationBudget.BReflection.GeometricMass.Peak
variable {K : Type} [CommRing K] [Nontrivial K] [Algebra ℚ K]
    {Y : K[X]} {w : RowInput K} (hy : Centered Y 32) (h : rows Y w=0)
include hy h

theorem equation (i : ℕ) (hi : i=6 ∨ i=5 ∨ i=3) :
    let d := point Y w
    0=offset d i+w.c*w.x*PolarLayer.drift d w i+w.c*(w.u-2*w.t)*d.L.coeff i+
      d.projected 11*(if i=3 then w.t-w.u else 0) := by
  let d := point Y w
  have j : d.projected 11=w.c*d.P := (upper hy h).1
  have q : d.P=w.x*d.H := (sectionT_ok hy w).P11
  have p : 0=PolarFinite.drift d w i+w.c*(w.u-2*w.t)*d.L.coeff i+
      d.projected 11*(if i=3 then w.t-w.u else 0) := paired hy h i hi
  have e : PolarLayer.drift d w i=d.H*(d.V.coeff 5*d.V.coeff i-d.V.coeff (i-3))+
      (PolarFinite.first d i+PolarFinite.excess d w i) := rfl
  change 0=offset d i+w.c*w.x*PolarLayer.drift d w i+w.c*(w.u-2*w.t)*d.L.coeff i+
      d.projected 11*(if i=3 then w.t-w.u else 0)
  rw [PolarFinite.drift,j,q] at p
  rw [offset,e,j,q]
  linear_combination p

theorem complete (hf : w.f=1) :
    Constraints (frame Y w) w.c (w.c*w.x) w.s w.r := by
  let d := point Y w
  let S := secS Y {w with c:=0}
  have dS := actual_second_shift_high_slopes hy w
  have s7 : S.coeff 7=0 := dS.1.symm.trans (congrFun h 0)
  have s6 : S.coeff 6=0 := dS.2.1.symm.trans (congrFun h 1)
  have s5 : S.coeff 5=0 := dS.2.2.1.symm.trans (congrFun h 2)
  have s3 : S.coeff 3=0 := dS.2.2.2.symm.trans (congrFun h 3)
  have a : d.projected 11=w.c*d.P := (upper hy h).1
  have b : d.projected 10= -(2*(w.c*w.s)) := (upper hy h).2.1
  have c : d.ninth= -(2*(w.c*w.r)) := (upper hy h).2.2.1
  have e : d.seventh= -(w.c*w.x)*d.J := (upper hy h).2.2.2
  have p : d.P=w.x*d.H := (sectionT_ok hy w).P11
  have j : d.L.coeff 3=d.J+d.k*d.G+d.l := by
    have f : d.F=1 := hf
    rw [Division.J,f]
    ring
  have l : d.L.coeff 6=1 := (sectionT_ok hy w).L6.trans hf
  have m : d.L.coeff 5=d.G := (sectionT_ok hy w).L5
  have q := equation hy h 6 (by decide)
  have r := equation hy h 5 (by decide)
  have t := equation hy h 3 (by decide)
  change 0=offset d 6+w.c*w.x*PolarLayer.drift d w 6+w.c*(w.u-2*w.t)*d.L.coeff 6+
    d.projected 11*(if 6=3 then w.t-w.u else 0) at q
  change 0=offset d 5+w.c*w.x*PolarLayer.drift d w 5+w.c*(w.u-2*w.t)*d.L.coeff 5+
    d.projected 11*(if 5=3 then w.t-w.u else 0) at r
  change 0=offset d 3+w.c*w.x*PolarLayer.drift d w 3+w.c*(w.u-2*w.t)*d.L.coeff 3+
    d.projected 11*(if 3=3 then w.t-w.u else 0) at t
  rw [ite_eq_right (by decide),mul_zero,add_zero,l] at q
  rw [ite_eq_right (by decide),mul_zero,add_zero,m] at r
  rw [ite_eq_left rfl,a,p,j] at t
  refine ⟨s7,s6,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change pair d S.coeff=0
    rw [pair,s5,s6,mul_zero,sub_zero]
  · change tri d S.coeff=0
    rw [tri,s3,s5,s6,mul_zero,mul_zero,sub_zero,sub_zero]
  · change d.projected 10+2*w.c*w.s=0
    rw [b];ring
  · change d.ninth+2*w.c*w.r=0
    rw [c];ring
  · have u : 0=d.projected 6+w.c*(coefficient d 6+(if 6=3 then w.t*(pOf Y (sectionT Y w)).coeff 11 else 0)) :=
      affine hy h 6 (by decide)
    rw [ite_eq_right (by decide),add_zero] at u
    exact u.symm
  · change d.projected 11+w.c*w.x*(-d.H)=0
    rw [a,p];ring
  · change d.seventh+w.c*w.x*d.J=0
    rw [e];ring
  · change pair d (offset d)+w.c*w.x*pair d (PolarLayer.drift d w)=0
    rw [pair,pair]
    linear_combination -r+d.G*q
  change tri d (offset d)+w.c*w.x*(tri d (PolarLayer.drift d w)-w.t*d.H)=0
  rw [tri,tri,p]
  linear_combination -t+d.k*r+(d.l+(d.J-w.x*d.H))*q

#print axioms equation
#print axioms complete
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.PolarFinite


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.PolarFinite
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
open MF25.ReflectionSixthPacket.Source
noncomputable section
set_option maxHeartbeats 1550000
set_option maxRecDepth 14500
open MultiplicationBudget.BReflection.GeometricMass
open MultiplicationBudget.BReflection.GeometricMass.Peak
open MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer
open MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer.Calc
local instance localPeakPol (T : Type) [CommRing T] [Algebra ℚ T] :
    Algebra ℚ (DualNumber T) := secondDualRatAlgebra T

variable {K : Type} [Field K]

def angle (v : ℕ→K) := plug (TrivSqZeroExt.inlHom K K ∘ v) (⟨0,1⟩:DualNumber K)

theorem constraints_down (a c b s r : K) (ha : a≠0) (z : Fin 16→K)
    (y : Fin 16→DualNumber K)
    (even : ∀ i : Fin 16, i.val=1 ∨ i.val=4 ∨ i.val=6 ∨ i.val=7 → z i=(y i).fst)
    (odd : ∀ i : Fin 16, ¬(i.val=1 ∨ i.val=4 ∨ i.val=6 ∨ i.val=7) → a*z i=(y i).snd)
    (p : let j := TrivSqZeroExt.inlHom K K
         Constraints y (j c) (j b) (j s) ⟨0,a*r⟩) :
    Constraints z c b s r := by
  let j := TrivSqZeroExt.inlHom K K
  change Constraints y (j c) (j b) (j s) ⟨0,a*r⟩ at p
  have one (i : Fin 16) (e : ¬(i.val=1 ∨ i.val=4 ∨ i.val=6 ∨ i.val=7))
      (k : y i=0) : z i=0 := by
    apply mul_left_cancel₀ ha
    rw [odd i e,k,mul_zero]
    rfl
  have aux (i k : Fin 16)
      (e : ¬(i.val=1 ∨ i.val=4 ∨ i.val=6 ∨ i.val=7))
      (f : ¬(k.val=1 ∨ k.val=4 ∨ k.val=6 ∨ k.val=7))
      (g : y i+j b*y k=0) : z i+b*z k=0 := by
    apply mul_left_cancel₀ ha
    rw [mul_add,mul_left_comm a b,odd i e,odd k f,mul_zero]
    have l := congrArg TrivSqZeroExt.snd g
    change (y i).snd+(b*(y k).snd+0*(y k).fst)=0 at l
    rwa [zero_mul,add_zero] at l
  refine ⟨one 0 (by decide) p.row0,?_,one 2 (by decide) p.row2,one 3 (by decide) p.row3,
    ?_,?_,?_,aux 8 12 (by decide) (by decide) p.p11,aux 9 13 (by decide) (by decide) p.p7,
    aux 10 14 (by decide) (by decide) p.p5,aux 11 15 (by decide) (by decide) p.p3⟩
  · rw [even 1 (by decide),p.row1]
    rfl
  · rw [even 4 (by decide)]
    exact congrArg TrivSqZeroExt.fst p.ten
  · apply mul_left_cancel₀ ha
    rw [mul_add,mul_left_comm a (2*c),odd 5 (by decide),mul_zero]
    have k := congrArg TrivSqZeroExt.snd p.nine
    change (y 5).snd+(2*c*(a*r)+(2*j c).snd*0)=0 at k
    rwa [mul_zero,add_zero] at k
  rw [even 7 (by decide),even 6 (by decide)]
  exact congrArg TrivSqZeroExt.fst p.six

variable [CharZero K]

theorem read_angle (v : ℕ→K) (i : Fin 16) :
    measure (angle v) i=(⟨(free v i).coeff 0,(free v i).coeff 1⟩:DualNumber K) := by
  let f := finiteScaleJet (RingHom.id K)
  have h : rat f ∘ lift v=angle v := by
    funext j
    let o : DualNumber K := ⟨0,1⟩
    change f (if j=16 then X else C (v j))=
      (if j=16 then o else TrivSqZeroExt.inlHom K K (v j))
    split
    · have e := finiteScaleJet_CX (RingHom.id K) 1
      rw [map_one,one_mul,map_one] at e
      exact e
    exact finiteScaleJet_C _ _
  rw [←h,←measure_map]
  rfl

theorem signed_angle (v : ℕ→K) (e : v 16=0) (i : Fin 16) :
    signedValue v i=
      if i.val=1 ∨ i.val=4 ∨ i.val=6 ∨ i.val=7 then (measure (angle v) i).fst
      else (measure (angle v) i).snd := by
  rw [signedValue,e,read_angle]
  split
  · exact (coeff_zero_eq_eval_zero _).symm
  change symmSlope 0 (free v i)=(free v i).coeff 1
  rw [symmSlope,neg_zero,←coeff_zero_eq_eval_zero,coeff_divX]
  norm_num
  ring

def angularInput (v : ℕ→K) (c : K) :=
  let j := TrivSqZeroExt.inlHom K K
  Constraints (measure (angle v)) (j c) (j (c*(v 0*v 6))) (j (v 0*v 4))
    ⟨0,v 0^3*(v 0^2*v 10)⟩

theorem angular_scaled (v : ℕ→K) (c : K) (z : Fin 16→K)
    (nv : v 0≠0) (no : v 16=0)
    (hz : ∀ i,signedValue v i=v 0^oddOffset i*z i)
    (p : angularInput v c) :
    Constraints z c (c*(v 0*v 6)) (v 0*v 4) (v 0^2*v 10) := by
  refine constraints_down _ _ _ _ _ (pow_ne_zero 3 nv) z (measure (angle v)) ?_ ?_ p
  · intro i hi
    have e := hz i
    rw [signed_angle v no,ite_eq_left hi,oddOffset,ite_eq_left hi,pow_zero,one_mul] at e
    exact e.symm
  intro i hi
  have e := hz i
  rw [signed_angle v no,ite_eq_right hi,oddOffset,ite_eq_right hi] at e
  exact e.symm

#print axioms angle
#print axioms constraints_down
#print axioms read_angle
#print axioms signed_angle
#print axioms angularInput
#print axioms angular_scaled
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.PolarFinite

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.PolarFinite
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
open MF25.ReflectionSixthPacket.Source
noncomputable section
set_option maxHeartbeats 1550000
set_option maxRecDepth 14500
open MultiplicationBudget.BReflection.GeometricMass
open MultiplicationBudget.BReflection.GeometricMass.Peak
open MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer
open MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer.Calc
local instance localPeakWitness (T : Type) [CommRing T] [Algebra ℚ T] :
    Algebra ℚ (DualNumber T) := secondDualRatAlgebra T
open MF25.ReflectionSixthPacket.Source.Calc MF25.ReflectionSixthPacket.RatJet
open MultiplicationBudget.BReflection.TransferBase64
open MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer.Weighted
section
variable {A K F : Type} [CommRing A] [IsDomain A] [Algebra ℚ A]
    [Field K] [CharZero K] [Field F] [CharZero F]

variable (s t : Side) (u v : A) (x : ℕ → A)
variable (ψ : A →ₐ[ℚ] F) (both : Bool)
    (hu : ψ u=0) (hv : Place ψ both v) (h : x 0=1)
include hu hv h


theorem angular_response (ι : A →ₐ[ℚ] K) (c : K)
    (nz : ι (launch s t u v x 0)≠0) (no : ι (launch s t u v x 16)=0)
    (p : angularInput (ι ∘ launch s t u v x) c) :
    let w := ι ∘ launch s t u v x
    ∃ r : Fin 16 → A, (∀ i, ψ (r i)=value (ψ ∘ x) (filter s t both i)) ∧
      Constraints (fun i => factorAt s t (ι u) (ι v) i*ι (r i))
        c (c*(w 0*w 6)) (w 0*w 4) (w 0^2*w 10) := by
  choose r hr using signal s t u v x ψ both hu hv h
  refine ⟨r,fun i => (hr i).2,angular_scaled _ _ _ nz no ?_ p⟩
  intro i
  rw [←signed_map,(hr i).1,factorAt,factorAt,map_mul,map_mul,map_mul,map_pow,map_pow,map_pow]
  rfl


#print axioms angular_response
end

variable {A K F : Type} [CommRing A] [IsDomain A] [Algebra ℚ A] [Field K] [CharZero K]
    [Field F] [CharZero F]

structure AngularWitness (ι : A →ₐ[ℚ] K) (ψ : A →ₐ[ℚ] F)
    (s t : Side) (u v : A) (w : ℕ → A) (c : K) : Prop where
  inj : Function.Injective ι
  a : ι u≠0
  b : ι v≠0
  eta : w 16=0
  unit : w 0=1
  small : ψ u=0
  inverse : ∃ g : A, ι g*c=1 ∧ ψ g=0
  rows : angularInput (ι ∘ launch s t u v w) c

variable {ι : A →ₐ[ℚ] K} {ψ : A →ₐ[ℚ] F} {s t : Side}
    {u v : A} {w : ℕ → A} {c : K}

theorem AngularWitness.observe (h : AngularWitness ι ψ s t u v w c) (q : Bool) (hv : Place ψ q v) :
    ∃ (z : Fin 16 → A) (g : A),
      Reduction ι.toRingHom ψ.toRingHom w c g ∧
      Chart s t (ι u) (ι v) c (ι ∘ w) (ι ∘ z) ∧ Base (ψ ∘ w) (ψ ∘ z) ∧
      ∀ i, ψ (z i)=value (ψ ∘ w) (filter s t q i) := by
  have nu : ι (launch s t u v w 0)≠0 := by rw [start _ _ _ _ _ h.unit,map_mul];exact mul_ne_zero h.a h.b
  have nw : ι (launch s t u v w 16)=0 := by
    have e (k : Side) : degree k 16=0 := by cases k <;> rfl
    rw [launch,advance,e,e,pow_zero,pow_zero,one_mul,one_mul]
    rw [h.eta,map_zero]
  obtain ⟨z,r,m⟩ := angular_response s t u v w ψ q h.small hv h.unit ι c nu nw h.rows
  rw [advanced] at m
  have chart : Chart s t (ι u) (ι v) c (ι ∘ w) (ι ∘ z) :=
    normalized h.a h.b (by rw [Function.comp_apply,h.unit,map_one]) m
  obtain ⟨g,b,l⟩ := h.inverse
  have j : Reduction ι.toRingHom ψ.toRingHom w c g := ⟨h.inj,h.unit,b,l⟩
  exact ⟨z,g,j,chart,reduce_base _ _ j chart,r⟩

theorem angular_outer_result (h : AngularWitness ι ψ .outer .outer u 1 w c) : allZero (ψ ∘ w) := by
  obtain ⟨z,_,r,a,_,e⟩ := h.observe false (map_one ψ)
  exact eliminate _ _ (reduce_outer _ _ r a) e

theorem angular_first_band (h : AngularWitness ι ψ .meeting .outer u v w c) (q : Bool)
    (hv : Place ψ q v) (l : linearForm (ψ (w 11)) (ψ (w 12)) (ψ (w 13)) (ψ (w 14))≠0) :
    vanishing (ψ ∘ w) ∧ (q=true → ψ (w 2)=0) := by
  obtain ⟨z,_,r,a,m,e⟩ := h.observe q hv
  have k : Center (ψ ∘ w) (ψ ∘ z) := by
    cases q
    · exact joint_read _ _ m.one e
    exact higher_read _ _ m.one e
  have n := index_nonzero _ _ k.toCommon m.q0 l
  obtain ⟨b,d⟩ := reduce_higher _ _ r h.small a n
  have y := central_zero _ _ k m b d
  refine ⟨y,?_⟩
  intro f
  subst q
  exact higher_b _ _ y m e

theorem angular_second_band (h : AngularWitness ι ψ .inner .meeting u v w c)
    (hv : ψ v=0) (l : linearForm (ψ (w 11)) (ψ (w 12)) (ψ (w 13)) (ψ (w 14))≠0) :
    vanishing (ψ ∘ w) := by
  obtain ⟨z,_,r,a,m,e⟩ := h.observe true hv
  have k : Center (ψ ∘ w) (ψ ∘ z) := lower_read _ _ m.one e
  have n := index_nonzero _ _ k.toCommon m.q0 l
  obtain ⟨b,d,_⟩ := reduce_lower _ _ r h.small a n
  change ψ v^4*ψ (z 8)*ψ (z 13)-ψ (z 9)*ψ (z 12)=0 at d
  rw [hv,zero_pow (by decide),zero_mul,zero_mul,zero_sub,neg_eq_zero] at d
  exact central_zero _ _ k m ((mul_eq_zero.mp d).resolve_left n) b

theorem angular_final_band (h : AngularWitness ι ψ .inner .meeting u 1 w c)
    (eta : ψ (w 16)=0) (l : linearForm (ψ (w 11)) (ψ (w 12)) (ψ (w 13)) (ψ (w 14))≠0) :
    relation (ψ ∘ w)=0 := by
  obtain ⟨z,_,r,a,m,e⟩ := h.observe false (map_one ψ)
  have k : Common (ψ ∘ w) (ψ ∘ z) := last_read _ _ m.one e
  have n := index_nonzero _ _ k m.q0 l
  obtain ⟨b,d,p⟩ := reduce_lower _ _ r h.small a n
  change ψ 1^4*ψ (z 8)*ψ (z 13)-ψ (z 9)*ψ (z 12)=0 at d
  change ψ 1^4*ψ (z 10)*ψ (z 13)-ψ (z 9)*ψ (z 14)=0 at p
  rw [map_one,one_pow,one_mul] at d p
  exact terminal _ (z:=ψ ∘ z) ⟨m.one,m.shift,m.linear,eta,m.q0,m.q2,m.q3,b,d,p,e⟩

#print axioms AngularWitness.observe
#print axioms angular_outer_result
#print axioms angular_first_band
#print axioms angular_second_band
#print axioms angular_final_band
#print axioms AngularWitness
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.PolarFinite
