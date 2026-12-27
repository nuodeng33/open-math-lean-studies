import FirstPeakTenthQuarticFrame
import FirstPeakCubic

/-! Exact projected low equations at a sixth unit. The ninth and fifth equations use the free odd displacement, with no assumption on its quotient by the square-zero factor. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source Tenth.Rescaled
namespace Thin
set_option maxHeartbeats 12000000
set_option maxRecDepth 62000
variable {R : Type} [CommRing R]

def clear (d : Division R) (z q c : R) (i : ℕ) :=
  let p := pOf d.Y d.T
  let f := level d z i-level d z 10*(d.V.coeff (i-2)-d.A*d.V.coeff i)-
    nine d z*d.V.coeff (i-1)
  z*f-c+q*(z*(p.coeff 8*d.V.coeff i-p.coeff i)-2*d.L.coeff i+(if i=3 then d.P else 0))

def six (d : Division R) (z q : R) := clear d z q (3*d.s-(d.A-2*d.k)) 6
def five (d : Division R) (z q : R) := clear d z q (3*d.r-(d.B-2*d.l)) 5
def three (d : Division R) (z q : R) :=
  clear d z q ((2*d.k*d.l-d.V.coeff 3)+3*(d.s*d.l+d.r*d.k)+4*d.s*d.r) 3-
    d.k*five d z q-d.l*six d z q

def flip (d : Division R) (e : R) (j : ℕ) :=
  let Q := d.Y/ₘd.T
  let U := wbar d.V d.W
  e^3*(shiftR0 Q d.V).coeff j+e^2*(shiftR1 Q d.V U).coeff j+
    e*(shiftR2 Q d.V U).coeff j+(shiftR3 Q d.V U).coeff j

def extra (d : Division R) (z e : R) :=
  z*(flip d e 5-d.G*flip d e 6)-e^2*(d.r-d.G*d.s)

def system [Algebra ℚ R] (d : Division R) (z q t e : R) : Fin 11 → R :=
  ![d.H,d.J+algebraMap ℚ R (1/2)*d.P,d.N,
    z*level d z 10+2*q*d.s,nine d z-t*level d z 10,level d z 11-q*d.P,
    seven d z+q*d.N,six d z q,five d z q,three d z q,extra d z e]

theorem clear_zero {d : Division R} {z q : R} (r : assemble d z 1 q=0)
    (c : R) (i : ℕ) (e : Tenth.Rescaled.low d z 1 q c i=0) : clear d z q c i=0 := by
  have a : 1*z*level d z 10+2*q*d.s=0 := congrFun r 1
  have b : 1*z*nine d z+2*q*d.r=0 := congrFun r 2
  dsimp only [clear,Tenth.Rescaled.low,Division.A] at *
  linear_combination e-(d.V.coeff (i-2)-d.V.coeff 6*d.V.coeff i)*a-d.V.coeff (i-1)*b

variable {K Γ : Type} [Field K] [CharZero K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {Y : K[X]} {w : RowInput K} {z q t e : K}
    (h : Model v Y w)

def input (Y : K[X]) (w : RowInput K) (z : K) :=
  trial Y (stub w 0 0 (z*w.s) (z*w.r)) (entry Y w)

include h

theorem exact_low (inv : z*w.t=1) (rel : q=z^2*w.c)
    (sn : w.s≠0) (td : w.r=t*w.s) (e : K) :
    ∀ i : Fin 11, 3≤ i.val → i.val≤9 → system (input Y w z) z q t e i=0 := by
  let d := input Y w z
  have m : assemble d z 1 q=0 := Tenth.Rescaled.actual h inv (by rwa [one_mul])
  have b : 1*z*level d z 10+2*q*d.s=0 := congrFun m 1
  have u : d.s*nine d z-d.r*level d z 10=0 := congrFun m 4
  have a : nine d z-t*level d z 10=0 := by
    have r : d.r=t*d.s := by change z*w.r=t*(z*w.s);rw [td];ring
    rw [r] at u
    exact (mul_eq_zero.mp (show d.s*(nine d z-t*level d z 10)=0 by
      linear_combination u)).resolve_left (mul_ne_zero (left_ne_zero_of_mul_eq_one inv) sn)
  have k : six d z q=0 := clear_zero m _ 6 (congrFun m 5)
  have l : five d z q=0 := clear_zero m _ 5 (congrFun m 6)
  have j : three d z q=0 := by
    rw [three,l,k,mul_zero,mul_zero,sub_zero,sub_zero]
    exact clear_zero m _ 3 (congrFun m 7)
  have p : 1*level d z 11-q*d.P=0 := congrFun m 0
  have y : 1*seven d z+q*d.N=0 := congrFun m 3
  rw [one_mul] at b p y
  intro i hi hi'
  rcases (show i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact b
  · exact a
  · exact p
  · exact y
  · exact k
  · exact l
  exact j

theorem exact_extra (hf : w.f=1) (he : e*w.x=1) (z : K) :
    extra (input Y w z) z e=0 := by
  let d := input Y w z
  have g : d.G=w.g := rfl
  have k (j : ℕ) (hj : j=6 ∨ j=5) :
      flip d e j=e^2*(if j=6 then w.s else w.r)-e^3*((if j=6 then 1 else w.g)*w.u) := by
    let T := sectionT Y w
    let V := vOf Y T
    let W := wOf Y T
    let Q := Y/ₘT
    let U := wbar V W
    let a := (shiftR1 Q V U).coeff j
    let b := (shiftR2 Q V U).coeff j
    let c := (shiftR3 Q V U).coeff j
    have t := cubic_row h.center w h.solve j (by omega)
    have q : d.T=T := original_prefix h.center w _ _ _ _
    rw [flip,Division.V,Division.W,q]
    dsimp only at t ⊢
    have r : (lOf Y (sectionT Y w)).coeff j=(if j=6 then 1 else w.g) := by
      rcases hj with rfl|rfl
      · exact (sectionT_ok h.center w).L6.trans hf
      exact (sectionT_ok h.center w).L5
    have f : shiftLin w.s w.r U j=(if j=6 then w.s else w.r) := by
      rcases hj with rfl|rfl <;> rfl
    rw [r,ite_eq_right (by omega : j≠3),sub_zero,f] at t
    change e^3*(shiftR0 Q V).coeff j+e^2*a+e*b+c=_
    change 0=(shiftR0 Q V).coeff j+w.x*a+w.x^2*b+w.x^3*c+
      (if j=6 then 1 else w.g)*w.u-w.x*(if j=6 then w.s else w.r) at t
    linear_combination -e^3*t-(e^2*(a-(if j=6 then w.s else w.r))+
      e*(e*w.x+1)*b+((e*w.x)^2+e*w.x+1)*c)*he
  change extra d z e=0
  rw [extra,g,k 5 (by decide),k 6 (by decide),
    show d.r=z*w.r from rfl,show d.s=z*w.s from rfl]
  norm_num
  ring

#print axioms clear_zero
#print axioms exact_low
#print axioms exact_extra
end Thin
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
