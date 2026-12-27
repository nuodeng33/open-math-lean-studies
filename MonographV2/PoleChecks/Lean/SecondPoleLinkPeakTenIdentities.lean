import SecondPoleLinkPeakShiftMagnitude
import SecondPoleLinkPeakPolarWitness
import FirstPeakWide
import FirstPeakTenthQuarticFrame
import FirstPeakTenthVertical
import SecondPoleLinkPeakTenTransport

/- Ring versions of the two polynomial identities in FirstPeakWide and
FirstPeakCubeSlots. In particular the coefficient ring can have nilpotents. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.PolarFinite
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
open MF25.ReflectionSixthPacket.Source
open MultiplicationBudget.BReflection.GeometricMass.Peak
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 28000

open MultiplicationBudget.BReflection.GeometricMass.Peak.Wide
variable {K : Type} [CommRing K]

theorem decomposition (T V W L P O : K[X]) (t s r : K) :
    main T V W L P O t 0 s r=lower T V W L P O 1 t s r-cube W t s r := by
  simp only [main,small,dFactor,lower,quad,lin,cube,Q,Wide.J,E,B,map_mul,map_sub,
    map_neg,map_pow,map_zero,map_one,map_ofNat]
  ring

theorem dilation (T V W L P O : K[X]) (z t s r : K) :
    C (z^3)*main T V W L P O t 0 s r=
    C z*lower T V W L P O z (z*t) (z*s) (z*r)-cube W (z*t) (z*s) (z*r) := by
  rw [decomposition]
  simp only [lower,quad,lin,cube,Q,Wide.J,E,B,map_mul,map_pow,map_neg,map_sub,map_one,map_ofNat]
  ring


theorem square_slots {W : K[X]} (hw : Centered W 4) :
    (W*W).coeff 8=1 ∧ (W*W).coeff 7=0 ∧ (W*W).coeff 6=2*W.coeff 2 ∧
    (W*W).coeff 5=2*W.coeff 1 ∧ (W*W).coeff 3=2*W.coeff 2*W.coeff 1 := by
  have c (i : ℕ) (hi : i≤8) := coeff_window hw.degree.le hw.degree.le i hi
  have w3 : W.coeff 3=0 := hw.prev (by decide)
  rw [c 8 (by decide),c 7 (by decide),c 6 (by decide),c 5 (by decide),c 3 (by decide)]
  norm_num [divWindow,hw.top,w3]
  repeat' apply And.intro
  all_goals ring

theorem cube_slots {V W : K[X]} (hv : Centered V 8) (hw : Centered W 4) (t s r : K) :
    let p := cube W t s r
    let k := W.coeff 2
    let l := W.coeff 1
    sweep V 7 p=0 ∧
    sweep V 6 p=t^2*(3*s-t*(V.coeff 6-2*k)) ∧
    sweep V 5 p=t^2*(3*r-t*(V.coeff 5-2*l)) ∧
    sweep V 3 p=t^3*(2*k*l-V.coeff 3)+3*t^2*(s*l+r*k)+4*t*s*r := by
  obtain ⟨a,b,c,d,e⟩ := square_slots hw
  have w3 : W.coeff 3=0 := hw.prev (by decide)
  have v7 : V.coeff 7=0 := hv.prev (by decide)
  have w5 : W.coeff 5=0 := coeff_eq_zero_above hw.degree.le (by decide)
  have w6 : W.coeff 6=0 := coeff_eq_zero_above hw.degree.le (by decide)
  have w7 : W.coeff 7=0 := coeff_eq_zero_above hw.degree.le (by decide)
  have b0 : (B s r).natDegree≤2 := by unfold B;compute_degree!
  have e0 : (E W t s r).natDegree≤4 :=
    bound_add_same ((natDegree_C_mul_le ..).trans hw.degree.le) (b0.trans (by decide))
  have e3 : (E W t s r).coeff 3=0 := by
    rw [E,coeff_add,coeff_C_mul,w3,coeff_eq_zero_above b0 (by decide)]
    ring
  have bb : B s r*B s r=C (s^2)*X^4+C (2*s*r)*X^3+C (r^2)*X^2 := by
    simp only [B,map_pow,map_mul,map_ofNat]
    ring
  have wb : W*B s r=C s*(X^2*W)+C r*(X^1*W) := by unfold B;ring
  dsimp only
  simp only [sweep,cube,wb,bb,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X_pow_mul',
    a,b,c,d,e,e3,coeff_eq_zero_above e0 (by decide : 4<5),
    coeff_eq_zero_above e0 (by decide : 4<6),coeff_eq_zero_above e0 (by decide : 4<7),
    coeff_eq_zero_above e0 (by decide : 4<8)]
  norm_num [w3,w5,w6,w7,hw.top,v7]
  repeat' apply And.intro
  all_goals ring


theorem vanish_cube {V W : K[X]} (hv : Centered V 8) (hw : Centered W 4)
    (s r : K) (i : ℕ) (hi : i=11 ∨ i=10 ∨ i=9 ∨ i=7) : sweep V i (Wide.cube W 1 s r)=0 := by
  by_cases j : i=7
  · subst i;exact (cube_slots hv hw 1 s r).1
  have u : 8 < i := by omega
  have d : (Wide.B s r).natDegree≤2 := by unfold Wide.B;compute_degree!
  have t : (Wide.cube W 1 s r).natDegree≤8 := by
    unfold Wide.cube Wide.E
    have e := hw.degree.le
    compute_degree!
    have b := d.trans (by decide : 2≤4)
    exact ⟨Nat.add_le_add e (max_le e b),Nat.add_le_add b b⟩
  rw [sweep,coeff_eq_zero_above t u,coeff_eq_zero_above hv.degree.le u,mul_zero,sub_zero]


#print axioms decomposition
#print axioms dilation
#print axioms square_slots
#print axioms cube_slots
#print axioms vanish_cube
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.PolarFinite


/- The two rescalings are performed in a commutative algebra. The
only required multiplier is a specified inverse of t or c. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.PolarFinite
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
open MF25.ReflectionSixthPacket.Source
open MultiplicationBudget.BReflection.GeometricMass.Peak
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 28000

variable {K : Type} [CommRing K] [Nontrivial K] [Algebra ℚ K]
    {Y : K[X]} {w : RowInput K} {z a b l k e : K}

def tenEntry (Y : K[X]) (w : RowInput K) := (pOf Y (sectionT Y w)).coeff 11
def tenStub (w : RowInput K) (t c s r : K) : RowInput K :=
  ⟨w.a,w.b,w.d,w.f,w.g,0,t,0,c,s,r⟩

theorem ten_prefix (hy : Centered Y 32) (w : RowInput K) (t c s r : K) :
    prefixT Y (tenStub w t c s r) (tenEntry Y w)=sectionT Y w := by
  rw [tenEntry,(sectionT_ok hy w).P11,section_h hy]
  exact recovers_section Y w

theorem ten_seventh (hy : Centered Y 32) (h : rows Y w=0) :
    let d := PolarLayer.point Y w
    w.x*d.J=d.N := by
  change w.x*(peakDivision Y w).J=(secV Y w).coeff 4*tenEntry Y w-
    (pOf Y (sectionT Y w)).coeff 7
  rw [tenEntry,←peak_forced_entry hy]
  exact (peak_seventh hy h).symm

section
open MultiplicationBudget.BReflection.GeometricMass.Peak.Tenth.Rescaled
  (level low nine seven equations assemble)

theorem ten_quartic (hy : Centered Y 32) (h : rows Y w=0) (ht : z*w.t=1) (hb : b=a*(z^2*w.c)) :
    equations Y (tenStub w 0 0 (z*w.s) (z*w.r)) ((tenEntry Y w)) z a b=0 := by
  let d := PolarLayer.point Y w
  let q := input Y (sectionT Y w) (tenStub w 0 0 (z*w.s) (z*w.r)) ((tenEntry Y w))
  let P := pOf Y d.T
  have hv : Centered d.V 8 := v_top hy (section_center _ _)
  have hw : Centered d.W 4 := w_top hy (section_center _ _)
  have base (i : ℕ) :
      z^3*d.projected i=z*level q z i-sweep d.V i (Wide.cube d.W 1 q.s q.r) := by
    have f := dilation d.T d.V d.W d.L P (Y%ₘd.T) z w.t w.s w.r
    have g : main d.T d.V d.W d.L P (Y%ₘd.T) w.t 0 w.s w.r=d.Remainder :=
      main_value hy w 0
    rw [g,ht] at f
    have t := congrArg (sweep d.V i) f
    rw [sweep_scale,sweep_sub,sweep_scale] at t
    exact t
  have high (i : ℕ) (hi : i=11 ∨ i=10 ∨ i=9 ∨ i=7) :
      level q z i=z^2*d.projected i := by
    have t := base i
    rw [vanish_cube hv hw _ _ _ hi,sub_zero] at t
    linear_combination -w.t*t-(level q z i-z^2*d.projected i)*ht
  have n : nine q z=z^2*d.ninth := by
    rw [nine,high 9 (by decide),high 11 (by decide),Division.ninth,show q.A=d.A from rfl]
    ring
  have s : seven q z=z^2*d.seventh := by
    rw [seven,high 7 (by decide),n,high 10 (by decide),high 11 (by decide),Division.seventh,
      show q.A=d.A from rfl,show q.B=d.B from rfl,show q.V=d.V from rfl]
    ring
  have chk (i : ℕ) (hi : i=6 ∨ i=5 ∨ i=3) (c : K)
      (ec : sweep d.V i (Wide.cube d.W 1 q.s q.r)=c) : low q z a b c i=0 := by
    let v := 2*(q.s*q.V.coeff (i-2)+q.r*q.V.coeff (i-1))-z*P.coeff i-2*q.L.coeff i-
       (2*q.s*q.V.coeff 6-z*P.coeff 8)*q.V.coeff i+(if i=3 then q.P else 0)
    have eq : v=z*(coefficient d i+(if i=3 then w.t*(tenEntry Y w) else 0)) := by
      change 2*(z*w.s*d.V.coeff (i-2)+z*w.r*d.V.coeff (i-1))-z*P.coeff i-2*d.L.coeff i-
        (2*(z*w.s)*d.V.coeff 6-z*P.coeff 8)*d.V.coeff i+(if i=3 then (tenEntry Y w) else 0)=
        z*(2*(w.s*d.V.coeff (i-2)+w.r*d.V.coeff (i-1))-P.coeff i-2*w.t*d.L.coeff i-
        (2*w.s*d.V.coeff 6-P.coeff 8)*d.V.coeff i+(if i=3 then w.t*(tenEntry Y w) else 0))
      split
      · linear_combination (2*d.L.coeff i-(tenEntry Y w))*ht
      linear_combination 2*d.L.coeff i*ht
    have t := base i
    rw [ec] at t
    have y : 0=d.projected i+w.c*(coefficient d i+(if i=3 then w.t*(tenEntry Y w) else 0)) :=
      affine hy h i (by omega)
    change a*(z*level q z i-c)+b*v=0
    rw [←t,hb,eq]
    linear_combination -a*z^3*y
  have u : d.projected 11=w.c*d.P := (upper hy h).1
  have y : d.projected 10= -(2*(w.c*w.s)) := (upper hy h).2.1
  have f : d.ninth= -(2*(w.c*w.r)) := (upper hy h).2.2.1
  have i7 : d.seventh= -(w.c*w.x)*d.J := (upper hy h).2.2.2
  have j : w.x*d.J=d.N := ten_seventh hy h
  obtain ⟨_,m6,m5,m3⟩ := cube_slots hv hw 1 q.s q.r
  simp only [one_pow,one_mul,mul_one] at m6 m5 m3
  rw [Tenth.Rescaled.equations,trial,ten_prefix hy]
  change assemble q z a b=0
  funext i
  fin_cases i
  · change a*level q z 11-b*q.P=0
    rw [high 11 (by decide),u,hb,show q.P=d.P from rfl];ring
  · change a*z*level q z 10+2*b*q.s=0
    rw [high 10 (by decide),y,hb,show q.s=z*w.s from rfl];ring
  · change a*z*nine q z+2*b*q.r=0
    rw [n,f,hb,show q.r=z*w.r from rfl];ring
  · change a*seven q z+b*q.N=0
    rw [s,i7,hb,show q.N=d.N from rfl,←j];ring
  · change q.s*nine q z-q.r*level q z 10=0
    rw [n,f,high 10 (by decide),y,show q.s=z*w.s from rfl,show q.r=z*w.r from rfl];ring
  · exact chk 6 (by decide) _ m6
  · exact chk 5 (by decide) _ m5
  exact chk 3 (by decide) _ m3
end

section
open MultiplicationBudget.BReflection.GeometricMass.Peak.Tenth.Vertical
  (part finish equations assemble)

theorem ten_vertical (hy : Centered Y 32) (h : rows Y w=0) (nz : z*w.c=1)
    (m : b=a*(w.c*w.x)) (n : k=l*(w.c*w.x)) (t : e=l*(w.c*(w.u-2*w.t))) :
    equations Y w ((tenEntry Y w)) z a b l k e=0 := by
  let d := PolarLayer.point Y w
  have r : trial Y {w with c:=0} ((tenEntry Y w))=d := by
    have p : prefixT Y {w with c:=0} ((tenEntry Y w))=sectionT Y w :=
      ten_prefix hy w 0 0 0 0
    rw [trial,p]
    rfl
  have h11 : d.projected 11=w.c*d.P := (upper hy h).1
  have h7 : d.seventh= -(w.c*w.x)*d.J := (upper hy h).2.2.2
  have key : d.P=w.x*d.H := (sectionT_ok hy w).P11
  have hj : w.x*d.J-d.N=0 := sub_eq_zero.mpr (ten_seventh hy h)
  have middle (i : ℕ) (hi : i=6 ∨ i=5 ∨ i=3) : part d z i=0 := by
    have h0 : 0=d.projected i+w.c*(coefficient d i+(if i=3 then d.t*d.P else 0)) :=
      affine hy h i (by omega)
    rw [part]
    linear_combination -z*h0-(coefficient d i+(if i=3 then d.t*d.P else 0))*nz
  have last (i : ℕ) (hi : i=6 ∨ i=5 ∨ i=3) : finish d w l k e i=0 := by
    have q : 0=PolarLayer.offset d i+w.c*w.x*PolarLayer.drift d w i+
      w.c*(w.u-2*w.t)*d.L.coeff i+d.projected 11*(if i=3 then d.t-w.u else 0) :=
      equation hy h i hi
    rw [finish,n,t]
    by_cases h3 : i=3
    · rw [ite_eq_left h3,ite_eq_left h3,h11] 
      rw [ite_eq_left h3,h11] at q
      have et : d.t=w.t := rfl
      rw [et] at q ⊢
      linear_combination -l*q
    rw [ite_eq_right h3,ite_eq_right h3]
    rw [ite_eq_right h3] at q
    linear_combination -l*q
  rw [Tenth.Vertical.equations,r]
  funext i
  fin_cases i
  · change z*d.seventh+d.N=0
    rw [h7]
    linear_combination -w.x*d.J*nz-hj
  · exact middle 6 (by decide)
  · exact middle 5 (by decide)
  · exact middle 3 (by decide)
  · change a*d.projected 11-b*d.H=0
    rw [h11,key,m];ring
  · change a*d.seventh+b*d.J=0
    rw [h7,m];ring
  · exact last 6 (by decide)
  · exact last 5 (by decide)
  exact last 3 (by decide)
end

#print axioms tenEntry
#print axioms tenStub
#print axioms ten_prefix
#print axioms ten_seventh
#print axioms ten_quartic
#print axioms ten_vertical
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.PolarFinite
