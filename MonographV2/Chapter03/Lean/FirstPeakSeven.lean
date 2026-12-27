import FirstPeakSmall
import BRowScheme

/-! The seven projected first remainder coefficients of the monomial
target with arbitrary fifth and sixth pivots and independent low
displacements. No second quotient condition is imposed here. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Small
open Polynomial OrderedB BRowBridge
open MF25.ReflectionSixthPacket MF25.ReflectionSixthPacket.Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 33000

def Dslot (i : ℕ) :=
  slot T i+u 2*slot W i+(if i=2 then u 4 else Z)+
    (if i=1 then u 5 else Z)+(if i=0 then u 3 else Z)

def testD : Bool := (List.range 13).all fun j => Expr.agrees 0 (slot D j) (Dslot j)

def rem (i : ℕ) := Expr.lit (diff 0 Y D Q i)
def row (i : ℕ) := rem i-rem 8*slot V i

theorem agreesD : testD=true := by decide +kernel

variable {K : Type} [Field K] [CharZero K] (x : ℕ → K) (hx : x 0^(0+1)=0)

theorem read_ite (b : Prop) [Decidable b] (p q : Expr) :
    (if b then p else q).read x=if b then p.read x else q.read x := by split <;> rfl

theorem read_Dslot (i : ℕ) :
    (Dslot i).read x=(dFactor (poly x T) (poly x W) (data x).t (data x).c
      (data x).s (data x).r).coeff i := by
  rw [dFactor,coeff_add,coeff_add,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul_X_pow,
    coeff_C_mul,coeff_X,coeff_C]
  simp only [Dslot,Expr.read_add,Expr.read_mul,slot_read,read_ite,zero_read,
    var_read _ (by decide : 2<42),var_read _ (by decide : 4<42),
    var_read _ (by decide : 5<42),var_read _ (by decide : 3<42)]
  rw [mul_ite,mul_one,mul_zero]
  rfl

include hx

theorem D_eq : secD (poly x Y) (data x)=poly x D := by
  ext i
  by_cases hi : i<13
  · have e := Expr.eq_of_agrees x hx (List.all_eq_true.mp agreesD i (List.mem_range.mpr hi))
    rw [slot_read,read_Dslot] at e
    rw [secD,secW,section_eq x hx,w_eq x hx]
    exact e.symm
  · have t := secD_center (centered x (by decide) topY) (data x)
    rw [coeff_eq_zero_of_natDegree_lt (t.degree.trans_lt (by omega)),
      coeff_eq_zero_of_natDegree_lt ((centered x (by decide) topD).degree.trans_lt (by omega))]

theorem R_eq (j : ℕ) : (rem j).read x=(secR (poly x Y) (data x)).coeff j := by
  rw [secR,D_eq x hx,(division x hx (by decide) topD okD okQ div3).2]
  exact value_diff x hx _ okD okQ j

theorem row_eq (j : ℕ) : (row j).read x=(secRsub (X^32) (data x)).coeff j := by
  have c : secC (poly x Y) (data x)=poly x V := by
    rw [secC,cFactor,lowCorr,show (data x).x=0 from rfl,show (data x).u=0 from rfl,
      map_zero,zero_mul,add_zero,sub_zero,secV,section_eq x hx,v_eq x hx]
  rw [row,Expr.read_sub,Expr.read_mul,R_eq x hx,R_eq x hx,slot_read,←target x,
    secRsub,coeff_sub,coeff_C_mul,secBeta,c]

def Rest (w : RowInput K) := ∀ j : ℕ, j=11 ∨ j=10 ∨ j=9 ∨ j=7 ∨ j=6 ∨ j=5 ∨ j=3 →
  (secRsub (X^32) w).coeff j=0

theorem row_values (e : Rest (data x)) :
    value x low11=0 ∧ value x low10=0 ∧ value x low9=0 ∧ value x low7=0 ∧ value x low6=0 ∧ value x low5=0 ∧ value x low3=0 := by
  have h (i : ℕ) (p : RP) (hi : i=11 ∨ i=10 ∨ i=9 ∨ i=7 ∨ i=6 ∨ i=5 ∨ i=3)
      (ok : Expr.agrees 0 (row i) (Expr.lit p)=true) : value x p=0 :=
    (Expr.eq_of_agrees x hx ok).symm.trans ((row_eq x hx i).trans (e i hi))
  exact ⟨h 11 low11 (by decide) (by decide +kernel),
    h 10 low10 (by decide) (by decide +kernel),
    h 9 low9 (by decide) (by decide +kernel),
    h 7 low7 (by decide) (by decide +kernel),
    h 6 low6 (by decide) (by decide +kernel),
    h 5 low5 (by decide) (by decide +kernel),
    h 3 low3 (by decide) (by decide +kernel)⟩

#print axioms agreesD
#print axioms D_eq
#print axioms row_eq
#print axioms row_values
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Small
