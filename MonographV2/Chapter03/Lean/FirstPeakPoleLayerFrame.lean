import FirstPeakTieCompensate
import FirstPeakSixMixedActual

/-! At infinity in c the combinations with the quotient are polynomial in every variable except c. Neither x nor the odd displacement is divided out. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace PolarLayer
variable {A : Type} [CommRing A]
def offset (d : Division A) (i : ℕ) :=
  d.projected i-d.projected 10*(d.V.coeff (i-2)-d.V.coeff 6*d.V.coeff i)-
    d.ninth*d.V.coeff (i-1)

def drift (d : Division A) (w : RowInput A) (i : ℕ) :=
  let V := d.V
  let U := wbar V d.W
  let Q := d.Y/ₘd.T
  d.H*(V.coeff 5*V.coeff i-V.coeff (i-3))+
    ((shiftR1 Q V U).coeff i+
      (w.x*((shiftR2 Q V U).coeff i+w.x*(shiftR3 Q V U).coeff i)-
        (if i=6 then d.s else if i=5 then d.r else d.s*U.coeff 1+d.r*U.coeff 2)))

def tri (d : Division A) (f : ℕ → A) : A :=
  f 3-d.k*f 5-(d.l+(d.J-d.P))*f 6

def pair (d : Division A) (f : ℕ → A) : A :=
  f 5-d.G*f 6

def assemble (d : Division A) (w : RowInput A) (S : A[X]) : Fin 16 → A :=
  ![S.coeff 7,S.coeff 6,pair d S.coeff,tri d S.coeff,d.projected 10,d.ninth,coefficient d 6,
    d.projected 6,d.projected 11,d.seventh,pair d (offset d),tri d (offset d),-d.H,d.J,
    pair d (drift d w),tri d (drift d w)-d.t*d.H]

def point [Algebra ℚ A] (Y : A[X]) (w : RowInput A) :=
  input Y (sectionT Y w) {w with c:=0} ((pOf Y (sectionT Y w)).coeff 11)

def frame [Algebra ℚ A] (Y : A[X]) (w : RowInput A) :=
  assemble (point Y w) w (secS Y {w with c:=0})

structure Constraints (x : Fin 16 → A) (c b s r : A) : Prop where
  row0 : x 0=0
  row1 : x 1=0
  row2 : x 2=0
  row3 : x 3=0
  ten : x 4+2*c*s=0
  nine : x 5+2*c*r=0
  six : x 7+c*x 6=0
  p11 : x 8+b*x 12=0
  p7 : x 9+b*x 13=0
  p5 : x 10+b*x 14=0
  p3 : x 11+b*x 15=0

variable {K Γ : Type} [Field K] [CharZero K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {Y : K[X]} {w : RowInput K}

theorem equation (h : Model v Y w) (i : ℕ) (hi : i=6 ∨ i=5 ∨ i=3) :
    let d := point Y w
    0=offset d i+w.c*w.x*drift d w i+w.c*(w.u-2*w.t)*d.L.coeff i+
      d.projected 11*(if i=3 then w.t-w.u else 0) := by
  let d := point Y w
  have j : d.projected 11=w.c*d.P := (Tie.upper h).1
  have q : d.P=w.x*d.H := (sectionT_ok h.center w).P11
  have p : 0=Tie.drift d w i+w.c*(w.u-2*w.t)*d.L.coeff i+
      d.projected 11*(if i=3 then w.t-w.u else 0) := Tie.paired h i hi
  have e : drift d w i=d.H*(d.V.coeff 5*d.V.coeff i-d.V.coeff (i-3))+
      (Tie.first d i+Tie.excess d w i) := rfl
  change 0=offset d i+w.c*w.x*drift d w i+w.c*(w.u-2*w.t)*d.L.coeff i+
      d.projected 11*(if i=3 then w.t-w.u else 0)
  rw [Tie.drift,j,q] at p
  rw [offset,e,j,q]
  linear_combination p

theorem all (h : Model v Y w) (hf : w.f=1) :
    Constraints (frame Y w) w.c (w.c*w.x) w.s w.r := by
  let d := point Y w
  let S := secS Y {w with c:=0}
  have s7 : S.coeff 7=0 := by
    change (secS Y {w with c:=0}).coeff 7=0
    rw [Constant.seventh_identity h.center]
    exact (Constant.seventh_identity h.center w).symm.trans (congrFun h.solve 0)
  have s (i : ℕ) (hi : i=6 ∨ i=5 ∨ i=3) : S.coeff i=(secS Y w).coeff i := by
    unfold S
    rw [cubic_shift h.center _ i hi,cubic_shift h.center w i hi]
    rfl
  have s6 : S.coeff 6=0 := (s _ (by decide : 6=6 ∨ 6=5 ∨ 6=3)).trans (congrFun h.solve 1)
  have s5 : S.coeff 5=0 := (s 5 (by decide)).trans (congrFun h.solve 2)
  have s3 : S.coeff 3=0 := (s 3 (by decide)).trans (congrFun h.solve 3)
  have a : d.projected 11=w.c*d.P := (Tie.upper h).1
  have b : d.projected 10= -(2*(w.c*w.s)) := (Tie.upper h).2.1
  have c : d.ninth= -(2*(w.c*w.r)) := (Tie.upper h).2.2.1
  have e : d.seventh= -(w.c*w.x)*d.J := (Tie.upper h).2.2.2
  have p : d.P=w.x*d.H := (sectionT_ok h.center w).P11
  have j : d.L.coeff 3=d.J+d.k*d.G+d.l := by
    have f : d.F=1 := hf
    rw [Division.J,f]
    ring
  have l : d.L.coeff 6=1 := (sectionT_ok h.center w).L6.trans hf
  have m : d.L.coeff 5=d.G := (sectionT_ok h.center w).L5
  have q := equation h 6 (by decide)
  have r := equation h 5 (by decide)
  have t := equation h 3 (by decide)
  change 0=offset d 6+w.c*w.x*drift d w 6+w.c*(w.u-2*w.t)*d.L.coeff 6+
    d.projected 11*(if 6=3 then w.t-w.u else 0) at q
  change 0=offset d 5+w.c*w.x*drift d w 5+w.c*(w.u-2*w.t)*d.L.coeff 5+
    d.projected 11*(if 5=3 then w.t-w.u else 0) at r
  change 0=offset d 3+w.c*w.x*drift d w 3+w.c*(w.u-2*w.t)*d.L.coeff 3+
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
  · have u : 0=d.projected 6+w.c*(coefficient d 6+(if 6=3 then w.t*entry Y w else 0)) :=
      Tie.affine h 6 (by decide)
    rw [ite_eq_right (by decide),add_zero] at u
    exact u.symm
  · change d.projected 11+w.c*w.x*(-d.H)=0
    rw [a,p];ring
  · change d.seventh+w.c*w.x*d.J=0
    rw [e];ring
  · change pair d (offset d)+w.c*w.x*pair d (drift d w)=0
    rw [pair,pair]
    linear_combination -r+d.G*q
  change tri d (offset d)+w.c*w.x*(tri d (drift d w)-w.t*d.H)=0
  rw [tri,tri,p]
  linear_combination -t+d.k*r+(d.l+(d.J-w.x*d.H))*q

#print axioms equation
#print axioms all
end PolarLayer
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
