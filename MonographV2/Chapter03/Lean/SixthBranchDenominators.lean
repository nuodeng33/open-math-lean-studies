import SixthBranchCandidates

/-! Identify both divisor corrections coefficient by coefficient. -/
namespace MF25.ReflectionSixthPacket.Source.Calc.Plan
open RatJet MultiplicationBudget MultiplicationBudget.BRowBridge Lift Polynomial
set_option maxHeartbeats 1500000
set_option maxRecDepth 30000
variable (a : Plan)

def Dslot (i : ℕ) :=
  slot a.T i+point a.b 6*slot a.W i+(if i=2 then point a.b 3 else zero)+
    (if i=1 then point a.b 9*root else zero)+(if i=0 then point a.b 8+num (2/27) else zero)

def Uslot (i : ℕ) :=
  (if i=4 then num 1 else zero)+(if i=2 then slot a.V 6-slot a.W 2 else zero)+
    (if i=1 then slot a.V 5-slot a.W 1 else zero)

def Dtest : Bool :=
  (List.range 13).all fun j => Expr.agrees a.n (slot a.D j) (a.Dslot j)

def Utest : Bool :=
  (List.range 5).all fun j => Expr.agrees a.n (slot a.U j) (a.Uslot j)

structure Corrections : Prop where
  d : top a.D 12
  w : top a.W 4
  u : top a.U 4
  dtest : a.Dtest=true
  utest : a.Utest=true

variable {a : Plan} {A : Type} [CommRing A] [Algebra ℚ A]
noncomputable section

def view (a : Plan) (x : ℕ → A) := input (poly x a.Y) (poly x a.T) (frame a.b x) (a.p.read x)

theorem read_zero (x : ℕ → A) : zero.read x=0 := rfl

theorem read_if (x : ℕ → A) (b : Prop) [Decidable b] (p q : Expr) :
    (if b then p else q).read x=if b then p.read x else q.read x := by split <;> rfl

theorem Dslot_read (x : ℕ → A) (i : ℕ) :
    (a.Dslot i).read x=(dFactor (poly x a.T) (poly x a.W) (frame a.b x).t (frame a.b x).c
      (frame a.b x).s (frame a.b x).r).coeff i := by
  rw [dFactor,coeff_add,coeff_add,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul_X_pow,
    coeff_C_mul,coeff_X,coeff_C]
  simp only [Dslot,Expr.read_add,Expr.read_mul,slot_read,read_if,read_zero,num_read]
  rw [mul_ite,mul_one,mul_zero]
  rfl

theorem Uslot_read (x : ℕ → A) (i : ℕ) :
    (a.Uslot i).read x=(wbar (poly x a.V) (poly x a.W)).coeff i := by
  rw [wbar,coeff_add,coeff_add,coeff_X_pow,coeff_C_mul_X_pow,coeff_C_mul,coeff_X]
  simp only [Uslot,Expr.read_add,Expr.read_sub,slot_read,read_if,read_zero,num_read,map_one]
  rw [mul_ite,mul_one,mul_zero]

variable [Nontrivial A] (x : ℕ → A) (hn : x 0^(a.n+1)=0)
    (h : a.Base) (g : a.Corrections)
include hn h g

theorem literal_D : (a.view x).D=poly x a.D := by
  change dFactor (poly x a.T) (wOf (poly x a.Y) (poly x a.T)) (frame a.b x).t (frame a.b x).c
      (frame a.b x).s (frame a.b x).r=_
  rw [highW x hn h]
  ext i
  by_cases hi : i<13
  · have e := Expr.eq_of_agrees x hn (List.all_eq_true.mp g.dtest i (List.mem_range.mpr hi))
    rw [slot_read,Dslot_read] at e
    exact e.symm
  · have ht := dFactor_center (centered x (by decide) h.t) (centered x (by decide) g.w)
      (frame a.b x).t (frame a.b x).c (frame a.b x).s (frame a.b x).r
    rw [coeff_eq_zero_of_natDegree_lt (ht.degree.trans_lt (by omega)),
      coeff_eq_zero_of_natDegree_lt ((centered x (by decide) g.d).degree.trans_lt (by omega))]

theorem literal_U : wbar (a.view x).V (a.view x).W=poly x a.U := by
  change wbar (vOf (poly x a.Y) (poly x a.T)) (wOf (poly x a.Y) (poly x a.T))=_
  rw [highV x hn h,highW x hn h]
  ext i
  by_cases hi : i<5
  · have e := Expr.eq_of_agrees x hn (List.all_eq_true.mp g.utest i (List.mem_range.mpr hi))
    rw [slot_read,Uslot_read] at e
    exact e.symm
  · rw [coeff_eq_zero_of_natDegree_lt ((wbar_bound _ _).trans_lt (by omega)),
      coeff_eq_zero_of_natDegree_lt ((centered x (by decide) g.u).degree.trans_lt (by omega))]

#print axioms Dslot_read
#print axioms Uslot_read
#print axioms literal_D
#print axioms literal_U
end
end MF25.ReflectionSixthPacket.Source.Calc.Plan
