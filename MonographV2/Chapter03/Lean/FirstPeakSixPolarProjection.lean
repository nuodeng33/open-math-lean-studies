import FirstPeakSixPolarTable
import FirstPeakSixColumn
import FirstPeakSixStrip

/-! Verify the first odd section over arbitrary square-zero inputs. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Direction.Polar
open Polynomial OrderedB BRowBridge
open MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 44000

def L (j : ℕ) := Expr.lit (diff 1 T V W j)
def P (j : ℕ) := Expr.lit (diff 1 M T V j)
def raw {R : Type} [CommRing R] [Algebra ℚ R] (x : ℕ → R) : RowInput R :=
  ⟨0,x 0*(algebraMap ℚ R (3/8)*x 5),x 4,x 8,x 0*x 6,0,x 1,0,x 2,x 3,x 0*x 7⟩

variable {R : Type} [CommRing R] [Algebra ℚ R] [Nontrivial R]
    (x : ℕ → R) (hx : x 0^(1+1)=0)

include hx

omit [Nontrivial R] in
theorem target : poly x Y=X^32+C (x 0*x 5)*X^29 := by
  have z : value x []=0 := rfl
  have o : value x [(0,1)]=1 := (value_const x 1).trans (map_one _)
  have e := Expr.eq_of_agrees x hx (by decide +kernel :
    Expr.agrees 1 (.lit [(1073741825,1)]) (eps*letter 4)=true)
  rw [Expr.read_mul,eps_read,letter_read x (by decide : 4<42)] at e
  change value x [(1073741825,1)]=x 0*x (4+1) at e
  simp only [poly,Y,List.map_cons,List.map_nil,slotPoly,z,o,e,map_zero,map_one,zero_mul,
    zero_add,add_zero]
  ring

theorem v_eq : vOf (poly x Y) (poly x T)=poly x V := by
  rw [vOf,(division x hx (by decide) topT okT okM div0).1,
    (division x hx (by decide) topT okT okV div1).1]

theorem w_eq : wOf (poly x Y) (poly x T)=poly x W := by
  rw [wOf,v_eq x hx,(division x hx (by decide) topV okV okW div2).1]

theorem readL (j : ℕ) : (L j).read x=(lOf (poly x Y) (poly x T)).coeff j := by
  rw [lOf,v_eq x hx,(division x hx (by decide) topV okV okW div2).2]
  exact value_diff x hx _ okV okW j

theorem readP (j : ℕ) : (P j).read x=(pOf (poly x Y) (poly x T)).coeff j := by
  rw [pOf,(division x hx (by decide) topT okT okM div0).1,
    (division x hx (by decide) topT okT okV div1).2]
  exact value_diff x hx _ okT okV j

theorem prefix_eq : prefixT (poly x Y) (raw x) (0)=poly x T := by
  have z (p : Expr) (hp : Expr.agrees 1 p zro=true) : p.read x=0 :=
    (Expr.eq_of_agrees x hx hp).trans (zero_read _)
  have b (p : Expr) (i : ℕ) (hi : i<42) (hp : Expr.agrees 1 p (letter i)=true) :
      p.read x=x (i+1) := (Expr.eq_of_agrees x hx hp).trans (letter_read _ hi)
  have w (p : Expr) (i : ℕ) (hi : i<42) (hp : Expr.agrees 1 p (eps*letter i)=true) :
      p.read x=x 0*x (i+1) := by
    rw [Expr.eq_of_agrees x hx hp,Expr.read_mul,eps_read,letter_read x hi]
  refine free_eq (centered x (by decide) topY) _ _
    ⟨centered x (by decide) topT,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [←slot_read];exact z (slot T 10) (by decide +kernel)
  · rw [←slot_read]
    have e := Expr.eq_of_agrees x hx (by decide +kernel :
      Expr.agrees 1 (slot T 9) (eps*(num (3/8)*letter 4))=true)
    rw [Expr.read_mul,Expr.read_mul,eps_read,num_read,letter_read x (by decide : 4<42)] at e
    exact e
  · rw [←slot_read];exact b (slot T 8) 3 (by decide) (by decide +kernel)
  · rw [←slot_read];exact z (slot T 4) (by decide +kernel)
  · rw [←slot_read];exact z (slot T 0) (by decide +kernel)
  · rw [←readL x hx];exact z (L 7) (by decide +kernel)
  · rw [←readL x hx];exact b (L 6) 7 (by decide) (by decide +kernel)
  · rw [←readL x hx];exact w (L 5) 5 (by decide) (by decide +kernel)
  · rw [←readP x hx];exact z (P 11) (by decide +kernel)
  · rw [←readP x hx];exact z (P 10) (by decide +kernel)
  · rw [←readP x hx,v_eq x hx,←slot_read]
    rw [mul_zero];exact z (P 9) (by decide +kernel)

#print axioms target
#print axioms v_eq
#print axioms w_eq
#print axioms prefix_eq
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Direction.Polar

/-! Projection of the square-zero section onto the seven scalar equations. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Direction
open Source.Calc RatJet
namespace Polar
set_option maxHeartbeats 6000000

def Dslot (i : ℕ) :=
  slot T i+letter 0*slot W i+(if i=2 then letter 2 else zro)+
    (if i=1 then eps*letter 6 else zro)+(if i=0 then letter 1 else zro)
def testD : Bool := (List.range 13).all fun j => Expr.agrees 1 (slot D j) (Dslot j)
def rem (i : ℕ) := Expr.lit (diff 1 Y D Q i)
def row (i : ℕ) := rem i-rem 8*slot V i

theorem agreesD : testD=true := by decide +kernel

variable {R : Type} [CommRing R] [Algebra ℚ R] (x : ℕ → R)

theorem read_ite (b : Prop) [Decidable b] (p q : Expr) :
    (if b then p else q).read x=if b then p.read x else q.read x := by split <;> rfl

theorem read_Dslot (i : ℕ) :
    (Dslot i).read x=(dFactor (poly x T) (poly x W) (raw x).t (raw x).c
      (raw x).s (raw x).r).coeff i := by
  rw [dFactor,coeff_add,coeff_add,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul_X_pow,
    coeff_C_mul,coeff_X,coeff_C]
  simp only [Dslot,Expr.read_add,Expr.read_mul,slot_read,read_ite,zero_read,eps_read,
    letter_read x (by decide : 0<42),letter_read x (by decide : 2<42),
    letter_read x (by decide : 6<42),letter_read x (by decide : 1<42)]
  rw [mul_ite,mul_one,mul_zero]
  rfl

section
variable [Nontrivial R] (hx : x 0^(1+1)=0)
include hx

theorem D_eq : (trial (poly x Y) (raw x) 0).D=poly x D := by
  let d := trial (poly x Y) (raw x) 0
  ext i
  by_cases hi : i<13
  · have e := Expr.eq_of_agrees x hx (List.all_eq_true.mp agreesD i (List.mem_range.mpr hi))
    rw [slot_read,read_Dslot,←w_eq x hx] at e
    rw [trial,prefix_eq x hx]
    exact e.symm
  · have ht : Centered d.T 12 := prefix_top _ _ _
    have h : Centered d.D 12 :=
      dFactor_center ht (w_top (centered x (by decide) topY) ht) _ _ _ _
    rw [coeff_eq_zero_of_natDegree_lt (h.degree.trans_lt (by omega)),
      coeff_eq_zero_of_natDegree_lt ((centered x (by decide) topD).degree.trans_lt (by omega))]

theorem R_eq (j : ℕ) : (rem j).read x=(trial (poly x Y) (raw x) 0).Remainder.coeff j := by
  rw [Division.Remainder,D_eq x hx]
  change _=(poly x Y %ₘ poly x D).coeff j
  rw [(division x hx (by decide) topD okD okQ div3).2]
  exact value_diff x hx _ okD okQ j

theorem row_eq (j : ℕ) : (row j).read x=(trial (poly x Y) (raw x) 0).projected j := by
  rw [row,Expr.read_sub,Expr.read_mul,R_eq x hx,R_eq x hx,slot_read,←v_eq x hx,
    trial,prefix_eq x hx]
  rfl
end

variable {K : Type} [Field K] [CharZero K]
local instance : Algebra ℚ (DualNumber K) := secondDualRatAlgebra _

def Rows (v : ℕ → K) :=
    value v low11=0 ∧ value v low10=0 ∧ value v low9=0 ∧ value v low7=0 ∧
    value v low6=0 ∧ value v low5=0 ∧ value v low3=0

theorem proven_low (v : ℕ → K)
    (h : Low (trial (poly (jets v) Y) (raw (jets v)) 0)) : Rows v := by
  have z (i : ℕ) (hi : i=11 ∨ i=10 ∨ i=9 ∨ i=7 ∨ i=6 ∨ i=5 ∨ i=3) :
      (row i).read (jets v)=0 := (row_eq _ (jets_nil v) i).trans (h i hi)
  exact ⟨odd_read v (row 11) low11 (by decide +kernel) (by decide +kernel) (z 11 (by decide)),
    even_read v (row 10) low10 (by decide +kernel) (by decide +kernel) (z 10 (by decide)),
    odd_read v (row 9) low9 (by decide +kernel) (by decide +kernel) (z 9 (by decide)),
    odd_read v (row 7) low7 (by decide +kernel) (by decide +kernel) (z 7 (by decide)),
    even_read v (row 6) low6 (by decide +kernel) (by decide +kernel) (z 6 (by decide)),
    odd_read v (row 5) low5 (by decide +kernel) (by decide +kernel) (z 5 (by decide)),
    odd_read v (row 3) low3 (by decide +kernel) (by decide +kernel) (z 3 (by decide))⟩

#print axioms agreesD
#print axioms D_eq
#print axioms row_eq
#print axioms proven_low
end Polar
end Direction
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
