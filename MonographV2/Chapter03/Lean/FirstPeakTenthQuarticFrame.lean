import FirstPeakTieAffine
import FirstPeakCubeSlots

/-! Eight equations throughout the reciprocal quartic chart. The middle minor cancels c identically, including the endpoint where its scaled value vanishes. -/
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
variable {R S : Type} [CommRing R] [CommRing S]

def level (d : Division R) (z : R) (i : ℕ) :=
  let m := Wide.lower d.T d.V d.W d.L (pOf d.Y d.T) (d.Y%ₘd.T) z 1 d.s d.r
  m.coeff i-m.coeff 8*d.V.coeff i

def nine (d : Division R) (z : R) := level d z 9-d.A*level d z 11
def seven (d : Division R) (z : R) :=
  level d z 7-d.A*nine d z-d.B*level d z 10-d.V.coeff 4*level d z 11

def low (d : Division R) (z a b c : R) (i : ℕ) :=
  let p := pOf d.Y d.T
  let m := 2*(d.s*d.V.coeff (i-2)+d.r*d.V.coeff (i-1))-z*p.coeff i-2*d.L.coeff i-
     (2*d.s*d.V.coeff 6-z*p.coeff 8)*d.V.coeff i+(if i=3 then d.P else 0)
  a*(z*level d z i-c)+b*m

def assemble (d : Division R) (z a b : R) : Fin 8 → R :=
  ![a*level d z 11-b*d.P,a*z*level d z 10+2*b*d.s,a*z*nine d z+2*b*d.r,
    a*seven d z+b*d.N,d.s*nine d z-d.r*level d z 10,
    low d z a b (3*d.s-(d.A-2*d.k)) 6,low d z a b (3*d.r-(d.B-2*d.l)) 5,
    low d z a b ((2*d.k*d.l-d.V.coeff 3)+3*(d.s*d.l+d.r*d.k)+4*d.s*d.r) 3]

def equations [Algebra ℚ R] (Y : R[X]) (w : RowInput R) (p z a b : R) :=
  assemble (trial Y w p) z a b

variable {K Γ : Type} [Field K] [CharZero K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {Y : K[X]} {w : RowInput K} {z a b : K}

omit [CharZero K] in
theorem vanish_cube {V W : K[X]} (hv : Centered V 8) (hw : Centered W 4)
    (s r : K) (i : ℕ) (hi : i=11 ∨ i=10 ∨ i=9 ∨ i=7) : cut V i (Wide.cube W 1 s r)=0 := by
  by_cases j : i=7
  · subst i;exact (Wide.cube_slots hv hw 1 s r).1
  have u : 8< i := by omega
  have d : (Wide.B s r).natDegree≤2 := by unfold Wide.B;compute_degree!
  have t : (Wide.cube W 1 s r).natDegree≤8 := by
    unfold Wide.cube Wide.E
    have e := hw.degree.le
    compute_degree!
    exact ⟨Nat.add_le_add e (max_le e (d.trans (by decide))),
      (Nat.add_le_add d d).trans (by decide)⟩
  rw [cut,coeff_eq_zero_above t u,coeff_eq_zero_above hv.degree.le u,mul_zero,sub_zero]

theorem actual (h : Model v Y w) (ht : z*w.t=1) (hb : b=a*(z^2*w.c)) :
    equations Y (stub w 0 0 (z*w.s) (z*w.r)) (entry Y w) z a b=0 := by
  let d := Tie.point Y w
  let q := input Y (sectionT Y w) (stub w 0 0 (z*w.s) (z*w.r)) (entry Y w)
  let P := pOf Y d.T
  have hv : Centered d.V 8 := v_top h.center (section_center _ _)
  have hw : Centered d.W 4 := w_top h.center (section_center _ _)
  have nz : z≠0 := left_ne_zero_of_mul_eq_one ht
  have base (i : ℕ) :
      z^3*d.projected i=z*level q z i-cut d.V i (Wide.cube d.W 1 q.s q.r) := by
    have f := Wide.dilation d.T d.V d.W d.L P (Y%ₘd.T) z w.t w.s w.r
    have g : main d.T d.V d.W d.L P (Y%ₘd.T) w.t 0 w.s w.r=d.Remainder :=
      h.main_value 0
    rw [g,ht] at f
    have t := congrArg (cut d.V i) f
    rw [cut_scale,cut_sub,cut_scale] at t
    exact t
  have high (i : ℕ) (hi : i=11 ∨ i=10 ∨ i=9 ∨ i=7) :
      level q z i=z^2*d.projected i := by
    have t := base i
    rw [vanish_cube hv hw _ _ _ hi,sub_zero] at t
    apply mul_left_cancel₀ nz
    linear_combination -t
  have n : nine q z=z^2*d.ninth := by
    rw [nine,high 9 (by decide),high 11 (by decide),Division.ninth,show q.A=d.A from rfl]
    ring
  have s : seven q z=z^2*d.seventh := by
    rw [seven,high 7 (by decide),n,high 10 (by decide),high 11 (by decide),Division.seventh,
      show q.A=d.A from rfl,show q.B=d.B from rfl,show q.V=d.V from rfl]
    ring
  have chk (i : ℕ) (hi : i=6 ∨ i=5 ∨ i=3) (c : K)
      (ec : cut d.V i (Wide.cube d.W 1 q.s q.r)=c) : low q z a b c i=0 := by
    let v := 2*(q.s*q.V.coeff (i-2)+q.r*q.V.coeff (i-1))-z*P.coeff i-2*q.L.coeff i-
       (2*q.s*q.V.coeff 6-z*P.coeff 8)*q.V.coeff i+(if i=3 then q.P else 0)
    have eq : v=z*(coefficient d i+(if i=3 then w.t*entry Y w else 0)) := by
      change 2*(z*w.s*d.V.coeff (i-2)+z*w.r*d.V.coeff (i-1))-z*P.coeff i-2*d.L.coeff i-
        (2*(z*w.s)*d.V.coeff 6-z*P.coeff 8)*d.V.coeff i+(if i=3 then entry Y w else 0)=
        z*(2*(w.s*d.V.coeff (i-2)+w.r*d.V.coeff (i-1))-P.coeff i-2*w.t*d.L.coeff i-
        (2*w.s*d.V.coeff 6-P.coeff 8)*d.V.coeff i+(if i=3 then w.t*entry Y w else 0))
      split
      · linear_combination (2*d.L.coeff i-entry Y w)*ht
      linear_combination 2*d.L.coeff i*ht
    have t := base i
    rw [ec] at t
    have y : 0=d.projected i+w.c*(coefficient d i+(if i=3 then w.t*entry Y w else 0)) :=
      Tie.affine h i (by omega)
    change a*(z*level q z i-c)+b*v=0
    rw [←t,hb,eq]
    linear_combination -a*z^3*y
  have u : d.projected 11=w.c*d.P := (Tie.upper h).1
  have y : d.projected 10= -(2*(w.c*w.s)) := (Tie.upper h).2.1
  have f : d.ninth= -(2*(w.c*w.r)) := (Tie.upper h).2.2.1
  have i7 : d.seventh= -(w.c*w.x)*d.J := (Tie.upper h).2.2.2
  have j : w.x*d.J=d.N :=
    sub_eq_zero.mp ((Constant.seventh_identity h.center w).symm.trans (congrFun h.solve 0))
  obtain ⟨_,m6,m5,m3⟩ := Wide.cube_slots hv hw 1 q.s q.r
  simp only [one_pow,one_mul,mul_one] at m6 m5 m3
  rw [equations,trial,original_prefix h.center]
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

#print axioms vanish_cube
#print axioms actual
end Rescaled
end Tenth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
