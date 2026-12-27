import FirstPeakTenthQuarticFrame
import FirstPolePrefix

/-! Exact top four coefficients at the reciprocal endpoint. The eleventh is computed before setting the linear displacement to zero. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing PencilTwist
namespace Tenth
open MF25.ReflectionSixthPacket Source
namespace Rescaled
set_option maxHeartbeats 7800000
set_option maxRecDepth 62000
variable {R : Type} [CommRing R]
variable (d : Division R) (hv : Centered d.V 8) (hw : Centered d.W 4)
    (ht : Centered d.T 12) (hl : d.L.natDegree≤6)
    (hf : d.L.coeff 6=d.F) (hg : d.L.coeff 5=d.G)

def exactSlot (d : Division R) (i : ℕ) :=
  d.s^2*d.V.coeff (i-4)+2*d.s*d.r*d.V.coeff (i-3)+d.r^2*d.V.coeff (i-2)-
    d.s^2*d.T.coeff i-
    ((d.W*d.L).coeff i+2*d.s*d.L.coeff (i-2)+2*d.r*d.L.coeff (i-1))+
    (if i=7 then d.P else 0)

variable (hp : (pOf d.Y d.T).coeff 11=d.P)
include hv hw hp in
theorem expanded (i : ℕ) (hi : i=7 ∨ 8< i) : level d 0 i=exactSlot d i := by
  let V := d.V
  let W := d.W
  let P := pOf d.Y d.T
  let L := d.L
  let B := Wide.B d.s d.r
  have e : (Wide.E W 1 d.s d.r).natDegree≤4 := by
    have b : B.natDegree≤2 := by unfold B Wide.B;compute_degree!
    exact bound_add_same ((natDegree_C_mul_le ..).trans hw.degree.le) (b.trans (by decide))
  have hit : (Wide.E W 1 d.s d.r).coeff 4=1 := by
    rw [Wide.E,coeff_add,coeff_C_mul,show W.coeff 4=1 from hw.top,Wide.B,coeff_add,
      coeff_C_mul_X_pow,coeff_C_mul,coeff_X]
    norm_num
  let M := Wide.E W 1 d.s d.r
  have vp : V.coeff i=0 := by
    rcases hi with rfl|a
    · exact hv.prev (by decide)
    exact coeff_eq_zero_above hv.degree.le a
  have ej : (M*Wide.J V P 1 d.s d.r).coeff i= -(if i=7 then P.coeff 11 else 0) := by
    have u : M*Wide.J V P 1 d.s d.r=C (-(P.coeff 11))*(X^3*M)+
        C (-(d.s*P.coeff 11))*(X^1*M)+C (-(P.coeff 8-V.coeff 5*P.coeff 11)-d.r*P.coeff 11)*M := by
      simp only [Wide.J,one_mul,neg_mul]
      ring
    rw [u,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_C_mul,coeff_X_pow_mul',
      ite_eq_left (by omega),coeff_X_pow_mul',ite_eq_left (by omega),
      coeff_eq_zero_above e (by omega : 4< i-1),coeff_eq_zero_above e (by omega : 4< i)]
    rcases hi with rfl|a
    · rw [show (7:ℕ)-3=4 by decide,hit,ite_eq_left rfl];ring
    rw [coeff_eq_zero_above e (by omega : 4< i-3),ite_eq_right (by omega)]
    ring
  have v : B*B*V=C (d.s^2)*(X^4*V)+C (2*d.s*d.r)*(X^3*V)+C (d.r^2)*(X^2*V) := by
    simp only [B,Wide.B,map_mul,map_pow,map_ofNat]
    ring
  have l : Wide.Q W 1 d.s d.r*L=W*L+C (2*d.s)*(X^2*L)+C (2*d.r)*(X^1*L) := by
    simp only [Wide.Q,Wide.B,one_pow,map_one,map_mul,map_ofNat]
    ring
  have h : level d 0 i=(B*B*V).coeff i-d.s^2*d.T.coeff i-
      (Wide.Q W 1 d.s d.r*L).coeff i-(M*Wide.J V P 1 d.s d.r).coeff i := by
    have f : d.V.coeff i=0 := vp
    simp only [level,Wide.lower,Wide.quad,f,map_zero,zero_mul,mul_zero,
      zero_pow (by decide : 2≠0),sub_zero,add_zero,coeff_sub,coeff_C_mul]
    rfl
  rw [h,ej,v,l,exactSlot]
  simp only [coeff_add,coeff_C_mul,coeff_X_pow_mul',ite_eq_left (by omega : 4≤ i),
    ite_eq_left (by omega : 3≤ i),ite_eq_left (by omega : 2≤ i),ite_eq_left (by omega : 1≤ i),
    P,V,W,L,hp,sub_neg_eq_add]

include hv hw ht hl hp in
theorem eleven : level d 0 11=2*d.s*d.r := by
  have b : (d.W*d.L).natDegree≤10 :=
    natDegree_mul_le.trans (Nat.add_le_add hw.degree.le hl)
  rw [expanded d hv hw hp 11 (by decide),exactSlot]
  have t : d.T.coeff 11=0 := ht.prev (by decide)
  have v : d.V.coeff 7=0 := hv.prev (by decide)
  norm_num [t,v,hv.top,coeff_eq_zero_above hv.degree.le (by decide : 8<9),
    coeff_eq_zero_above hl (by decide : 6<9),coeff_eq_zero_above hl (by decide : 6<10),
    coeff_eq_zero_above b (by decide : 10<11)]

include hv hw hl in
theorem earlier :
    d.T.coeff 7=d.V.coeff 3+d.B*d.k+d.A*d.l ∧
    d.T.coeff 9=d.B+d.l ∧ d.T.coeff 10=d.A+d.k := by
  have e : d.T=d.L+d.V*d.W := (modByMonic_add_div _ _).symm
  have f (i : ℕ) (hi : 6< i) (hj : i≤12) : d.T.coeff i=
      Six.divWindow d.V d.W i (i-4) (min 8 i+1-(i-4)) := by
    have t := congrArg (fun p : R[X] => p.coeff i) e
    change d.T.coeff i=(d.L+d.V*d.W).coeff i at t
    rw [t,coeff_add,coeff_eq_zero_above hl hi,zero_add]
    exact Six.coeff_window hv.degree.le hw.degree.le i hj
  have v : d.V.coeff 7=0 := hv.prev (by decide)
  have w : d.W.coeff 3=0 := hw.prev (by decide)
  rw [f 7 (by decide) (by decide),f 9 (by decide) (by decide),f 10 (by decide) (by decide)]
  norm_num [Six.divWindow,hv.top,hw.top,v,w,Division.k,Division.l,Division.A,Division.B]

include hv hw ht hl hf hg hp in
theorem reduced_high (r : d.r=0) :
    level d 0 11=0 ∧ nine d 0= -d.G-d.l*d.s^2 ∧
    seven d 0= -d.J+(d.A-2*d.k)*d.G+(d.B-2*d.l)*d.F+d.P-2*d.s*d.G := by
  have w : d.W.coeff 3=0 := hw.prev (by decide)
  have k := earlier d hv hw hl
  have u := eleven d hv hw ht hl hp
  rw [r,mul_zero] at u
  have f (i : ℕ) (hi : i≤10) := Six.coeff_window hw.degree.le hl i hi
  rw [seven,nine,expanded d hv hw hp 7 (by decide),expanded d hv hw hp 9 (by decide),
      expanded d hv hw hp 10 (by decide),u]
  norm_num [exactSlot,f 7 (by decide),f 9 (by decide),f 10 (by decide),
    hf,hg,hw.top,w,Six.divWindow,r,k.1,k.2.1,k.2.2,
    coeff_eq_zero_above hl (by decide : 6<7),coeff_eq_zero_above hl (by decide : 6<8)]
  simp only [Division.J,Division.A,Division.B,Division.k,Division.l]
  repeat' apply And.intro
  all_goals ring

#print axioms expanded
#print axioms eleven
#print axioms earlier
#print axioms reduced_high
end Rescaled
end Tenth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
