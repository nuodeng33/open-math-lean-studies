import FirstPeakTenthVerticalTable
import FirstPeakSixColumn
import FirstPeakTransport

/-! The actual tenth section and its first correction over a square-zero input. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing PencilTwist
namespace Tenth
open MF25.ReflectionSixthPacket Source Source.Calc RatJet Direction
namespace Vertical
set_option maxHeartbeats 16200000
set_option maxRecDepth 65000
def L (j : ℕ) := Expr.lit (diff 1 T V W j)
def P (j : ℕ) := Expr.lit (diff 1 M T V j)
def raw {R : Type} [CommRing R] [Algebra ℚ R] (x : ℕ → R) : RowInput R :=
  ⟨1,x 0*x 7,x 1,x 2,x 0*x 8,0,x 3,0,0,0,0⟩

variable {R : Type} [CommRing R] [Algebra ℚ R] [Nontrivial R]
    (x : ℕ → R) (hx : x 0^(1+1)=0)

include hx

omit [Nontrivial R] in
theorem target : poly x Y=X^32+C (x 0*x 6)*X^29 := by
  have z : value x []=0 := rfl
  have o : value x [(0,1)]=1 := (value_const x 1).trans (map_one _)
  have e := Expr.eq_of_agrees x hx (by decide +kernel :
    Expr.agrees 1 (.lit [(68719476737,1)]) (eps*letter 5)=true)
  rw [Expr.read_mul,eps_read,letter_read x (by decide : 5<42)] at e
  change value x [(68719476737,1)]=x 0*x (5+1) at e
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

theorem prefix_eq : prefixT (poly x Y) (raw x) 0=poly x T := by
  have z (p : Expr) (hp : Expr.agrees 1 p zro=true) : p.read x=0 :=
    (Expr.eq_of_agrees x hx hp).trans (zero_read _)
  have b (p : Expr) (i : ℕ) (hi : i<42) (hp : Expr.agrees 1 p (letter i)=true) :
      p.read x=x (i+1) := (Expr.eq_of_agrees x hx hp).trans (letter_read _ hi)
  have w (p : Expr) (i : ℕ) (hi : i<42) (hp : Expr.agrees 1 p (eps*letter i)=true) :
      p.read x=x 0*x (i+1) := by
    rw [Expr.eq_of_agrees x hx hp,Expr.read_mul,eps_read,letter_read x hi]
  refine free_eq (centered x (by decide) topY) _ _
    ⟨centered x (by decide) topT,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [←slot_read]
    exact (Expr.eq_of_agrees x hx (by decide +kernel : Expr.agrees 1 (slot T 10) (num 1)=true)).trans
      (by rw [num_read,map_one];rfl)
  · rw [←slot_read];exact w (slot T 9) 6 (by decide) (by decide +kernel)
  · rw [←slot_read];exact b (slot T 8) 0 (by decide) (by decide +kernel)
  · rw [←slot_read];exact z (slot T 4) (by decide +kernel)
  · rw [←slot_read];exact z (slot T 0) (by decide +kernel)
  · rw [←readL x hx];exact z (L 7) (by decide +kernel)
  · rw [←readL x hx];exact b (L 6) 1 (by decide) (by decide +kernel)
  · rw [←readL x hx];exact w (L 5) 7 (by decide) (by decide +kernel)
  · rw [←readP x hx];exact z (P 11) (by decide +kernel)
  · rw [←readP x hx];exact z (P 10) (by decide +kernel)
  · rw [←readP x hx,mul_zero]
    exact z (P 9) (by decide +kernel)

def Dslot (i : ℕ) := slot T i+letter 2*slot W i
def testD : Bool := (List.range 13).all fun j => Expr.agrees 1 (slot D j) (Dslot j)
def rem (i : ℕ) := Expr.lit (diff 1 Y D Q i)
def row (i : ℕ) := rem i-rem 8*slot V i
def rr (i : ℕ) := Expr.lit (diff 1 YY1 V HH1 i)

omit hx in
theorem agreesD : testD=true := by decide +kernel

omit hx [Nontrivial R] in
theorem read_Dslot (i : ℕ) :
    (Dslot i).read x=(dFactor (poly x T) (poly x W) (raw x).t (raw x).c
      (raw x).s (raw x).r).coeff i := by
  simp only [Dslot,dFactor,raw,map_zero,zero_mul,add_zero,coeff_add,coeff_C_mul,
    Expr.read_add,Expr.read_mul,slot_read,letter_read x (by decide : 2<42)]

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

omit [Nontrivial R] in
theorem U_eq : poly x U=wbar (poly x V) (poly x W) := by
  have o : value x [(0,1)]=1 := (value_const x 1).trans (map_one _)
  have z : value x []=0 := rfl
  have v6 := Expr.eq_of_agrees x hx (by decide +kernel :
    Expr.agrees 1 (slot V 6-slot W 2) (slot U 2)=true)
  have v5 := Expr.eq_of_agrees x hx (by decide +kernel :
    Expr.agrees 1 (slot V 5-slot W 1) (slot U 1)=true)
  simp only [Expr.read_sub,slot_read] at v6 v5
  have e1 : (slot U 1).read x=value x [(68719476737,2), (4398046511105,-5)] := rfl
  have e2 : (slot U 2).read x=value x [(0,-5)] := rfl
  rw [wbar,v6,v5,←slot_read,←slot_read,e1,e2]
  simp only [poly,U,List.map_cons,List.map_nil,slotPoly,z,o,map_zero,map_one,zero_mul,
    zero_add,add_zero]
  ring

theorem rr_eq (i : ℕ) : (rr i).read x=
    (shiftR1 (poly x Y/ₘpoly x T) (poly x V) (wbar (poly x V) (poly x W))).coeff i := by
  rw [←U_eq x hx,(division x hx (by decide) topT okT okM div0).1,
    shiftR1,shiftH0,(division x hx (by decide) topV okV okHH0 div4).1,
    ←product_eq x hx okU okHH0,←show YY1=product 1 U HH0 from rfl,(division x hx (by decide) topV okV okHH1 div5).2]
  exact value_diff x hx _ okV okHH1 _

#print axioms target
#print axioms prefix_eq
#print axioms D_eq
#print axioms row_eq
#print axioms U_eq
#print axioms rr_eq
end Vertical
end Tenth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
