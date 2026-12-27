import FirstPeakLeaders
import FirstPeakFinite

/-! The lower odd displacement has zero ordinary residue for a sixth unit.
This statement uses the original two independent displacements and an arbitrary F. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open IsLocalRing Tail MF25.ReflectionSixthPacket Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 37000
namespace Small

def form11 := num (2)*u 4*u 5 +
    num (-2/3)*u 0*u 0*u 1*u 6 +
    num (-2/3)*u 1*u 2*u 6 +
    num (-1/27)*u 6*u 6*u 6

theorem express11 : Expr.agrees 0 (.lit low11) form11=true := by decide +kernel
def form9 := num (4)*u 0*u 0*u 0*u 5 +
    num (-1/3)*u 1*u 1*u 5 +
    num (2)*u 3*u 5 +
    num (7/3)*u 0*u 0*u 0*u 0*u 6 +
    num (-5/9)*u 0*u 1*u 1*u 6 +
    num (-2)*u 0*u 0*u 2*u 6 +
    num (-1)*u 2*u 2*u 6 +
    num (-2/3)*u 1*u 4*u 6

theorem express9 : Expr.agrees 0 (.lit low9) form9=true := by decide +kernel
def form7 := num (-2)*u 0*u 0*u 1*u 5 +
    num (-2)*u 1*u 2*u 5 +
    num (-4)*u 0*u 4*u 5 +
    num (-8/9)*u 0*u 0*u 0*u 1*u 6 +
    num (4/81)*u 1*u 1*u 1*u 6 +
    num (-4)*u 0*u 1*u 2*u 6 +
    num (-2/3)*u 1*u 3*u 6 +
    num (-2)*u 0*u 0*u 4*u 6 +
    num (-2)*u 2*u 4*u 6 +
    num (-1/3)*u 5*u 6*u 6 +
    num (-2/9)*u 0*u 6*u 6*u 6

theorem express7 : Expr.agrees 0 (.lit low7) form7=true := by decide +kernel
def form5 := num (-1)*u 0*u 0*u 0*u 0*u 5 +
    num (-1)*u 0*u 1*u 1*u 5 +
    num (-6)*u 0*u 0*u 2*u 5 +
    num (-3)*u 2*u 2*u 5 +
    num (-4)*u 0*u 3*u 5 +
    num (-4/3)*u 1*u 4*u 5 +
    num (-2/3)*u 0*u 0*u 0*u 0*u 0*u 6 +
    num (-8/9)*u 0*u 0*u 1*u 1*u 6 +
    num (-8/3)*u 0*u 0*u 0*u 2*u 6 +
    num (2/9)*u 1*u 1*u 2*u 6 +
    num (-6)*u 0*u 2*u 2*u 6 +
    num (-2)*u 0*u 0*u 3*u 6 +
    num (-2)*u 2*u 3*u 6 +
    num (-2)*u 0*u 1*u 4*u 6 +
    num (-1)*u 4*u 4*u 6 +
    num (1/27)*u 1*u 6*u 6*u 6

theorem express5 : Expr.agrees 0 (.lit low5) form5=true := by decide +kernel
def form3 := num (14/3)*u 0*u 0*u 0*u 1*u 5 +
    num (1/27)*u 1*u 1*u 1*u 5 +
    num (-6)*u 0*u 1*u 2*u 5 +
    num (-4/3)*u 1*u 3*u 5 +
    num (6)*u 0*u 0*u 4*u 5 +
    num (-4)*u 2*u 4*u 5 +
    num (10/3)*u 0*u 0*u 0*u 0*u 1*u 6 +
    num (4/27)*u 0*u 1*u 1*u 1*u 6 +
    num (-6)*u 0*u 0*u 1*u 2*u 6 +
    num (-2)*u 0*u 1*u 3*u 6 +
    num (14/3)*u 0*u 0*u 0*u 4*u 6 +
    num (1/9)*u 1*u 1*u 4*u 6 +
    num (-6)*u 0*u 2*u 4*u 6 +
    num (-4/3)*u 3*u 4*u 6 +
    num (-2/3)*u 5*u 5*u 6 +
    num (-1)*u 0*u 5*u 6*u 6 +
    num (-1/3)*u 0*u 0*u 6*u 6*u 6

theorem express3 : Expr.agrees 0 (.lit low3) form3=true := by decide +kernel

variable {K : Type} [Field K] [CharZero K]

theorem odd_constraints (w : RowInput K)
    (ha : w.a=0) (hb : w.b=0) (hg : w.g=0) (hx : w.x=0) (hu : w.u=0)
    (eq : Rest w) :
    2*w.s*w.r=0 ∧
    (2*w.c-w.f^2/3+4*w.d^3)*w.r=0 ∧
    (-2*w.d^2*w.f-4*w.d*w.s-2*w.f*w.t)*w.r=0 ∧
    (-6*w.d^2*w.t-4*w.d*w.c-w.d*w.f^2-4*w.f*w.s/3-3*w.t^2-w.d^4)*w.r=0 ∧
    (-6*w.d*w.f*w.t-4*w.f*w.c/3+14*w.d^3*w.f/3-4*w.t*w.s+6*w.d^2*w.s+w.f^3/27)*w.r=0 := by
  let x := word w
  rw [←recorded w ha hb hx hu] at eq
  have hz : x 0^(0+1)=0 := by rw [pow_one];rfl
  obtain ⟨a11,_,a9,a7,_,a5,a3⟩ := row_values x hz eq
  have q11 : form11.read x=0 := (Expr.eq_of_agrees x hz express11).symm.trans a11
  have q9 : form9.read x=0 := (Expr.eq_of_agrees x hz express9).symm.trans a9
  have q7 : form7.read x=0 := (Expr.eq_of_agrees x hz express7).symm.trans a7
  have q5 : form5.read x=0 := (Expr.eq_of_agrees x hz express5).symm.trans a5
  have q3 : form3.read x=0 := (Expr.eq_of_agrees x hz express3).symm.trans a3
  have z0 : (u 0).read x=w.d := var_read _ (by decide : 0<42)
  have z1 : (u 1).read x=w.f := var_read _ (by decide : 1<42)
  have z2 : (u 2).read x=w.t := var_read _ (by decide : 2<42)
  have z3 : (u 3).read x=w.c := var_read _ (by decide : 3<42)
  have z4 : (u 4).read x=w.s := var_read _ (by decide : 4<42)
  have z5 : (u 5).read x=w.r := var_read _ (by decide : 5<42)
  have z6 : (u 6).read x=w.g := var_read _ (by decide : 6<42)
  simp only [form11,form9,form7,form5,form3,Expr.read_mul,Expr.read_add,num_read,
    z0,z1,z2,z3,z4,z5,z6,hg,mul_zero,add_zero] at q11 q9 q7 q5 q3
  norm_num at q11 q9 q7 q5 q3
  refine ⟨?_,?_,?_,?_,?_⟩
  · rcases q11 with h|h <;> simp [h]
  · linear_combination q9
  · linear_combination q7
  · linear_combination q5
  · linear_combination q3

theorem r_zero (w : RowInput K)
    (ha : w.a=0) (hb : w.b=0) (hg : w.g=0) (hx : w.x=0) (hu : w.u=0)
    (hf : w.f≠0) (eq : Rest w) : w.r=0 := by
  by_contra nr
  obtain ⟨a,b,c,d,e⟩ := odd_constraints w ha hb hg hx hu eq
  have clear {y : K} (h : y*w.r=0) := (mul_eq_zero.mp h).resolve_right nr
  have s : w.s=0 := by linear_combination (clear a)/2
  have k : w.c=w.f^2/6-2*w.d^3 := by linear_combination (clear b)/2
  rw [s] at c
  have t : w.t= -w.d^2 := by
    have f : (w.t+w.d^2)*w.f=0 := by linear_combination -(clear c)/2
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp f).resolve_right hf)
  rw [s,k,t] at d e
  have d' : w.d*(6*w.d^3-w.f^2)=0 := by linear_combination 3*(clear d)/5
  have e' : w.f*(72*w.d^3-w.f^2)=0 := by linear_combination 27*(clear e)/5
  have j := (mul_eq_zero.mp e').resolve_left hf
  rcases mul_eq_zero.mp d' with m|m
  · rw [m] at j
    exact pow_ne_zero 2 hf (by linear_combination -j)
  exact pow_ne_zero 2 hf (by linear_combination (j-12*m)/11)

#print axioms odd_constraints
#print axioms r_zero
end Small

theorem Model.sixth_r {K : Type} [Field K] [CharZero K] [Algebra PencilField K] {A : ValuationSubring K} {Y : K[X]} {w : RowInput K}
    (h : Model A.valuation Y w) (hc : CenteredAtZero A.valuation)
    (a : A.valuation w.a<1) (b : A.valuation w.b<1) (f : A.valuation w.f=1)
    (g : A.valuation w.g<1) (t : A.valuation w.t≤1) (c : A.valuation w.c≤1) :
    A.valuation w.r<1 := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  obtain ⟨s,r⟩ := h.low_integral hc t (.inr (.inl f))
  have eq := h.low_specialization hc a b t c s r
  exact (red_vanish r).mp (Small.r_zero _ ((red_vanish h.a).mpr a) ((red_vanish h.b).mpr b)
    ((red_vanish h.g).mpr g) rfl rfl (fun e => ((red_vanish h.f).mp e).ne f) eq)

#print axioms Model.sixth_r
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
