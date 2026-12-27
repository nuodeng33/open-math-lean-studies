import FirstPeakThinFormal
import FirstPeakPoleLayerBounds
import FirstPeakThinTerminal

/-! Both endpoint weights and the common leading form at every intermediate scale. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Thin.Support
open MF25.ReflectionSixthPacket Source.Calc RatJet
open MultiplicationBudget.BReflection.TransferBase64 PolarLayer.Weighted
noncomputable section
set_option maxHeartbeats 58000000
set_option maxRecDepth 72000
def lowerWeight : ℕ → ℕ
  | 0 => 1
  | _ => 0

def upperWeight : ℕ → ℕ
  | 0 => 1
  | 2 => 3
  | 4 => 2
  | 6 => 2
  | 7 => 2
  | 9 => 2
  | 13 => 32
  | 14 => 28
  | 15 => 30
  | 16 => 26
  | 17 => 28
  | 18 => 24
  | 19 => 26
  | 20 => 22
  | 21 => 24
  | 22 => 20
  | 23 => 22
  | 24 => 18
  | 25 => 20
  | 26 => 16
  | 27 => 18
  | 28 => 14
  | 29 => 16
  | 30 => 12
  | 31 => 14
  | 32 => 10
  | 33 => 12
  | 34 => 8
  | 35 => 10
  | 36 => 6
  | 37 => 8
  | 38 => 4
  | 39 => 6
  | 40 => 2
  | 41 => 4
  | 42 => 2
  | _ => 0

def left : Fin 11 → ℕ := ![4,3,2,2,2,4,3,1,3,4,5]
def right : Fin 11 → ℕ := ![2,1,0,2,0,2,1,1,1,2,3]

theorem supports (i : Fin 11) :
    valid upperWeight (left i) (Calc.windows i)=true ∧
    valid lowerWeight (right i) (Calc.windows i)=true := by
  fin_cases i <;> decide +kernel

theorem range (i : Fin 11) : right i≤left i ∧ left i≤5 := by fin_cases i <;> decide

def part (inner : Bool) (i : Fin 11) :=
  face upperWeight lowerWeight (left i) (right i) true (!inner) (Calc.windows i)

def atom0 (i : ℕ) := Expr.lit (atom i 0)
def function (inner : Bool) : Fin 11 → Expr :=
  let s := if inner then atom0 0 else Expr.lit []
  let K := atom0 2
  let L := atom0 3
  let G := atom0 5
  let P := atom0 6
  let X := atom0 7
  let D := atom0 8
  let Q := atom0 9
  let Z := atom0 10
  let e := atom0 11
  let H := num (5/8)*K*L+num (1/3)*atom0 39-num (7/24)*atom0 0*atom0 41
  ![H,num (-5/1024)*s*K*K*K,num (-2/3)*G,num 2*X*Q-Z,D-G-s*(num (1/8)*X*X-num (1/24)*Z),
    num 2*D*X*X-num (2/3)*G*Z+num (1/216)*s*Z*Z-P*Q,
    num (5/1024)*s*K*K*K+K*G+L+num (3/2)*P-num 2*G*X-num 2*X*D-num (2/3)*G*Q-
      num (1/24)*s*(K-X)*Z,K-num 3*X-num 2*Q,
    L-num 3*D*X-num 2*G*Q-num (1/24)*s*Z*(num 3*K-num 6*X-Q),
    H-num 4*X*X*D+num 2*P*Q-num (4/3)*G*Z+num (5/512)*s*K*K*K*Q-
      num (5/128)*s*K*K*Z+num (1/36)*s*Z*Z,
    (L-K*G)*Z+X*(G-D)*e*e+num (5/128)*s*K*K*Z*e-num (1/24)*s*Z*e*e*e]

theorem compare (m : Bool) (i : Fin 11) :
    Expr.agrees 0 (.lit (PolarLayer.Weighted.clear (part m i))) (function m i)=true := by
  cases m <;> fin_cases i <;> decide +kernel

#print axioms supports
#print axioms range
#print axioms compare
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Thin.Support

/-! Scalar forms of the two weighted endpoints. The seventh row retains its compensated odd projection. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Thin.Support
open MF25.ReflectionSixthPacket Source.Calc RatJet
open MultiplicationBudget.BReflection.TransferBase64 PolarLayer.Weighted
noncomputable section
set_option maxHeartbeats 58000000
set_option maxRecDepth 72000
variable {F : Type} [Field F] [CharZero F]
def highEntry (v : ℕ → F) := 5*v 3*v 4/8+v 40/3-7*v 1*v 42/24
def innerFactor (m : Bool) (v : ℕ → F) := if m then v 1 else 0
def formula (m : Bool) (v : ℕ → F) : Fin 11 → F :=
  let u := innerFactor m v
  let K := v 3
  let L := v 4
  let G := v 6
  let P := v 7
  let X := v 8
  let D := v 9
  let Q := v 10
  let Z := v 11
  let e := v 12
  let H := highEntry v
  ![H,-5*u*K^3/1024,-2*G/3,2*X*Q-Z,D-G-u*(X^2/8-Z/24),2*D*X^2-2*G*Z/3+u*Z^2/216-P*Q,
    5*u*K^3/1024+K*G+L+3*P/2-2*G*X-2*X*D-2*G*Q/3-u*(K-X)*Z/24,
    K-3*X-2*Q,L-3*D*X-2*G*Q-u*Z*(3*K-6*X-Q)/24,
    H-4*X^2*D+2*P*Q-4*G*Z/3+5*u*K^3*Q/512-5*u*K^2*Z/128+u*Z^2/36,
    (L-K*G)*Z+X*(G-D)*e^2+5*u*K^2*Z*e/128-u*Z*e^3/24]

theorem read_atom (v : ℕ → F) (i : ℕ) (hi : i<42) :
    (atom0 i).read (adjust v)=v (i+1) := by
  change value (adjust v) (atom i 0)=_
  rw [value_atom _ hi (by decide),pow_zero,one_mul,adjust,ite_eq_right (by omega)]

theorem raw_value (v : ℕ → F) (m : Bool) (i : Fin 11) :
    (function m i).read (adjust v)=formula m v i := by
  have j : (if m then atom0 0 else Expr.lit []).read (adjust v)=innerFactor m v := by
    cases m
    · rfl
    exact read_atom v 0 (by decide)
  fin_cases i <;>
    simp [function,formula,highEntry,num_read,j,
      read_atom v 0 (by decide),
      read_atom v 2 (by decide),
      read_atom v 3 (by decide),
      read_atom v 5 (by decide),
      read_atom v 6 (by decide),
      read_atom v 7 (by decide),
      read_atom v 8 (by decide),
      read_atom v 9 (by decide),
      read_atom v 10 (by decide),
      read_atom v 11 (by decide),
      read_atom v 39 (by decide),
      read_atom v 41 (by decide)] <;>
    norm_num <;> ring

theorem read (v : ℕ → F) (z : v 0=1) (m : Bool) (i : Fin 11) :
    value v (part m i)=formula m v i := by
  have h : adjust v 0^(0+1)=0 := by rw [pow_one];rfl
  rw [clean v z]
  exact (Expr.eq_of_agrees (adjust v) h (compare m i)).trans (raw_value v m i)

#print axioms raw_value
#print axioms read
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Thin.Support

/-! Recover the endpoint systems from the original leading equations. The reciprocal equation is needed only at the inner endpoint with nonzero fifth direction. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Thin.Support
open MF25.ReflectionSixthPacket Source.Calc RatJet
open MultiplicationBudget.BReflection.TransferBase64 PolarLayer.Weighted
noncomputable section
set_option maxHeartbeats 58000000
set_option maxRecDepth 72000
variable {F : Type} [Field F] [CharZero F]
def Visible (v : ℕ → F) : Prop :=
  v 8≠0 ∨ v 10≠0 ∨ v 3≠0 ∨ v 4≠0 ∨ v 7≠0 ∨ 8*v 40-7*v 42≠0

structure Conditions (v : ℕ → F) (m : Bool) (r : Fin 11 → F) : Prop where
  one : v 0=1
  fixed : v 1=1
  unit : Visible v
  wide : m=false → v 6≠0 ∨ v 9≠0
  leading : ∀ i, r i=value v (part m i)
  low : ∀ i : Fin 11, 3≤ i.val → i.val≤9 → r i=0
  higher : v 7*(r 1-v 7/2)=r 0*r 2
  final : m=true → v 6≠0 → ∃ w : ℕ → F, (∀ i, i≠12 → w i=v i) ∧
    r 1-v 7/2=w 12*r 2 ∧ value w (part m 10)=0

variable {v : ℕ → F} {m : Bool} {r : Fin 11 → F} (s : Conditions v m r)
include s

theorem scalar (i : Fin 11) : r i=formula m v i := (s.leading i).trans (read v s.one _ _)

theorem primary :
    Face (innerFactor m v) (v 8) (v 10) (v 6) (v 11) (v 9) (v 3) (v 4) (v 7) (r 1-v 7/2)
        (r 2) (r 0) := by
  let u := innerFactor m v
  have z (i : Fin 11) (a : 3≤ i.val) (b : i.val≤9) : formula m v i=0 :=
    (scalar s i).symm.trans (s.low i a b)
  have h0 : r 0=highEntry v := scalar s 0
  have h1 : r 1= -5*u*v 3^3/1024 := scalar s 1
  have h2 : r 2= -2*v 6/3 := scalar s 2
  have h3 : 2*v 8*v 10-v 11=0 := z 3 (by decide) (by decide)
  have h4 : v 9-v 6-u*(v 8^2/8-v 11/24)=0 := z 4 (by decide) (by decide)
  have h5 : 2*v 9*v 8^2-2*v 6*v 11/3+u*v 11^2/216-v 7*v 10=0 :=
    z 5 (by decide) (by decide)
  have h6 : 5*u*v 3^3/1024+v 3*v 6+v 4+3*v 7/2-2*v 6*v 8-2*v 8*v 9-
    2*v 6*v 10/3-u*(v 3-v 8)*v 11/24=0 := z 6 (by decide) (by decide)
  have h7 : v 3-3*v 8-2*v 10=0 := z 7 (by decide) (by decide)
  have h8 : v 4-3*v 9*v 8-2*v 6*v 10-u*v 11*(3*v 3-6*v 8-v 10)/24=0 :=
    z 8 (by decide) (by decide)
  have h9 : highEntry v-4*v 8^2*v 9+2*v 7*v 10-4*v 6*v 11/3+
      5*u*v 3^3*v 10/512-5*u*v 3^2*v 11/128+u*v 11^2/36=0 := z 9 (by decide) (by decide)
  refine ⟨?_,by linear_combination -h3,by linear_combination h4,by linear_combination h7,
    by linear_combination h8,by linear_combination h1,h2,h6,by linear_combination h0+h9,
    h5,s.higher⟩
  by_contra! n
  obtain ⟨x,q⟩ := n
  rw [x,q] at h3 h7 h8 h6 h9
  have a : v 11=0 := by linear_combination -h3
  have b : v 3=0 := by linear_combination h7
  rw [a,b] at h8 h6
  have c : v 4=0 := by linear_combination h8
  rw [c] at h6
  have d : v 7=0 := by linear_combination 2*h6/3
  rw [a,b,highEntry,s.fixed] at h9
  have r0 : 8*v 40-7*v 42=0 := by linear_combination 24*h9
  have z0 := s.unit
  unfold Visible at z0
  exact (((((z0.resolve_left (not_ne_iff.mpr x)).resolve_left (not_ne_iff.mpr q)).resolve_left
    (not_ne_iff.mpr b)).resolve_left (not_ne_iff.mpr c)).resolve_left (not_ne_iff.mpr d)) r0

theorem impossible : False := by
  have b := primary s
  rcases Bool.eq_false_or_eq_true m with l|l
  · rw [innerFactor,l,ite_eq_right (by decide)] at b
    have d : v 9=v 6 := by simpa only [zero_mul,add_zero] using b.hd
    exact no_outer b ((s.wide l).elim id (fun n h => n (d.trans h)))
  rw [innerFactor,l,ite_eq_left rfl,s.fixed] at b
  apply no_inner b
  intro nz
  obtain ⟨w,e,j,u⟩ := s.final l nz
  have c : w 0=1 := (e 0 (by decide)).trans s.one
  rw [read w c] at u
  have t : (w 4-w 3*w 6)*w 11+w 8*(w 6-w 9)*w 12^2+
      5*innerFactor m w*w 3^2*w 11*w 12/128-innerFactor m w*w 11*w 12^3/24=0 := u
  rw [innerFactor,l,ite_eq_left rfl,e 1 (by decide),s.fixed,e 4 (by decide),e 3 (by decide),
    e 6 (by decide),e 11 (by decide),e 8 (by decide),e 9 (by decide)] at t
  exact ⟨w 12,j,by linear_combination t⟩

#print axioms scalar
#print axioms primary
#print axioms impossible
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Thin.Support
