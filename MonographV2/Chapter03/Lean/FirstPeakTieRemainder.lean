import FirstPeakTieSection
import BRowScheme

/-! Identify both shifted quotients and the projected remainder at a finite monomial input. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Tie
open Polynomial OrderedB BRowBridge
open MF25.ReflectionSixthPacket MF25.ReflectionSixthPacket.Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 33000

def Dslot (i : ℕ) :=
  slot T i+u 4*slot W i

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
  simp only [Dslot,Expr.read_add,Expr.read_mul,slot_read,var_read _ (by decide : 4<42),
    dFactor,data,map_zero,zero_mul,add_zero,coeff_add,coeff_C_mul]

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


theorem row_eq (j : ℕ) : (row j).read x=(trial (X^32) (data x) 0).projected j := by
  rw [row,Expr.read_sub,Expr.read_mul,R_eq x hx,R_eq x hx,slot_read,←target x,
    trial,prefix_zero _ _ rfl,←v_eq x hx,←section_eq x hx]
  rfl

theorem U_eq : poly x U=wbar (poly x V) (poly x W) := by
  have o : value x [(0,1)]=1 := (value_const x 1).trans (map_one _)
  have z : value x []=0 := rfl
  have v6 := Expr.eq_of_agrees x hx (by decide +kernel :
    Expr.agrees 0 (slot V 6-slot W 2) (slot U 2)=true)
  have v5 := Expr.eq_of_agrees x hx (by decide +kernel :
    Expr.agrees 0 (slot V 5-slot W 1) (slot U 1)=true)
  simp only [Expr.read_sub,slot_read] at v6 v5
  have e1 : (slot U 1).read x=value x [(64,-5)] := rfl
  have e2 : (slot U 2).read x=value x [(0,-5)] := rfl
  rw [wbar,v6,v5,←slot_read,←slot_read,e1,e2]
  simp only [poly,U,List.map_cons,List.map_nil,slotPoly,z,o,map_zero,map_one,zero_mul,
    zero_add,add_zero]
  ring

def R1 (i : ℕ) := Expr.lit (diff 0 Y1 V H1 i)

theorem R1_eq (j : ℕ) :
    let d := trial ((X:K[X])^32) (data x) 0
    (R1 j).read x=(shiftR1 (d.Y/ₘd.T) d.V (wbar d.V d.W)).coeff j := by
  dsimp only
  rw [←target x,trial,prefix_zero _ _ rfl]
  change _=(shiftR1 (poly x Y/ₘsectionT (poly x Y) (data x))
    (vOf (poly x Y) (sectionT (poly x Y) (data x)))
    (wbar (vOf (poly x Y) (sectionT (poly x Y) (data x)))
      (wOf (poly x Y) (sectionT (poly x Y) (data x))))).coeff j
  rw [section_eq x hx,v_eq x hx,w_eq x hx,←U_eq x hx,shiftR1,shiftH0,
    (division x hx (by decide) topT okT okM div0).1,
    (division x hx (by decide) topV okV okH0 div4).1,←product_eq x hx okU okH0,←product_check,
    (division x hx (by decide) topV okV okH1 div5).2]
  exact value_diff x hx _ okV okH1 _

#print axioms D_eq
#print axioms row_eq
#print axioms U_eq
#print axioms R1_eq
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Tie
