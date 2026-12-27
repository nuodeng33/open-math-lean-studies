import FirstPeakLayerPull
import BRowScheme
import SixthBranchFreeSection

/-! The weighted input recovers the exact ordered prefix over any rational algebra with the specified nilpotence. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.FiniteLayer
open MF25.ReflectionSixthPacket Source.Calc RatJet
open MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 48000
open Polynomial OrderedB BRowBridge Source
variable {A : Type} [CommRing A] [Algebra ℚ A] (x : ℕ → A)
def data : RowInput A :=
  ⟨Ast.read x,Bst.read x,(entry 2 1).read x,1,Gst.read x,Xst.read x,
    Tst.read x,Ust.read x,Cst.read x,Sst.read x,Rst.read x⟩

def eH := slot V 3-slot V 6*slot W 1-slot V 5*slot W 2+num 2*slot W 2*slot W 1
def eP := Xst*eH

variable [Nontrivial A] (hx : x 0^(7+1)=0)
include hx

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

theorem recover_prefix : prefixT (poly x Y) (data x) (eP.read x)=poly x T := by
  have z (p : Expr) (hp : Expr.agrees 7 p O=true) : p.read x=0 :=
    (Expr.eq_of_agrees x hx hp).trans (read_zero _)
  refine free_eq (centered x (by decide) topY) _ _
    ⟨centered x (by decide) topT,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [←slot_read]
    exact Expr.eq_of_agrees x hx (by decide +kernel : Expr.agrees 7 (slot T 10) Ast=true)
  · rw [←slot_read]
    exact Expr.eq_of_agrees x hx (by decide +kernel : Expr.agrees 7 (slot T 9) Bst=true)
  · rw [←slot_read]
    exact Expr.eq_of_agrees x hx (by decide +kernel : Expr.agrees 7 (slot T 8) (entry 2 1)=true)
  · rw [←slot_read];exact z (slot T 4) (by decide +kernel)
  · rw [←slot_read];exact z (slot T 0) (by decide +kernel)
  · rw [←readL x hx];exact z (L 7) (by decide +kernel)
  · rw [←readL x hx]
    exact (Expr.eq_of_agrees x hx (by decide +kernel : Expr.agrees 7 (L 6) (num 1)=true)).trans
      ((num_read _ _).trans (map_one _))
  · rw [←readL x hx]
    exact Expr.eq_of_agrees x hx (by decide +kernel : Expr.agrees 7 (L 5) Gst=true)
  · rw [←readP x hx]
    exact Expr.eq_of_agrees x hx (by decide +kernel : Expr.agrees 7 (P 11) eP=true)
  · rw [←readP x hx];exact z (P 10) (by decide +kernel)
  · rw [←readP x hx,v_eq x hx,←slot_read]
    exact Expr.eq_of_agrees x hx (by decide +kernel :
      Expr.agrees 7 (P 9) (slot V 6*eP)=true)

theorem sec_eq : sectionT (poly x Y) (data x)=poly x T := by
  have v : eH.read x=hOf (poly x Y) (poly x T) := by
    simp only [eH,Expr.read_add,Expr.read_sub,Expr.read_mul,slot_read,num_read,
      ←v_eq x hx,←w_eq x hx,map_ofNat]
    rfl
  have g := prefix_h (centered x (by decide) topY) (data x) (eP.read x)
  rw [recover_prefix x hx] at g
  have q : eP.read x=(data x).x*hOf (poly x Y) (T3 (poly x Y) (data x)) := by
    rw [eP,Expr.read_mul,v,g]
    rfl
  rw [←recovers_section,←q,recover_prefix x hx]

#print axioms recover_prefix
#print axioms sec_eq
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.FiniteLayer

/-! Read the quartic correction and both monic divisors directly, including the independent constant of the octic. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.FiniteLayer
open MF25.ReflectionSixthPacket Source.Calc RatJet
open MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 48000
open Polynomial OrderedB BRowBridge
variable {A : Type} [CommRing A] [Algebra ℚ A] (x : ℕ → A)
theorem read_if (b : Prop) [Decidable b] (p q : Expr) :
    (if b then p else q).read x=if b then p.read x else q.read x := by split <;> rfl

theorem read_d (i : ℕ) :
    (Dst i).read x=(dFactor (poly x T) (poly x W) (data x).t (data x).c
      (data x).s (data x).r).coeff i := by
  rw [dFactor,coeff_add,coeff_add,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul_X_pow,
    coeff_C_mul,coeff_X,coeff_C]
  simp only [Dst,Expr.read_add,Expr.read_mul,slot_read,read_if,read_zero]
  rw [mul_ite,mul_one,mul_zero]
  rfl

theorem read_b (i : ℕ) :
    (Bslot i).read x=(poly x V-(C (data x).x*poly x U+C (data x).u)).coeff i := by
  simp only [Bslot,Expr.read_sub,Expr.read_add,Expr.read_mul,slot_read,read_if,read_zero,
    coeff_sub,coeff_add,coeff_C_mul,coeff_C]
  rfl

variable [Nontrivial A] (hx : x 0^(7+1)=0)
include hx

omit [Nontrivial A] in
theorem U_eq : poly x U=wbar (poly x V) (poly x W) := by
  have o : value x [(0,1)]=1 := (value_const x 1).trans (map_one _)
  have z : value x []=0 := rfl
  have v6 := Expr.eq_of_agrees x hx (by decide +kernel :
    Expr.agrees 7 (slot V 6-slot W 2) (slot U 2)=true)
  have v5 := Expr.eq_of_agrees x hx (by decide +kernel :
    Expr.agrees 7 (slot V 5-slot W 1) (slot U 1)=true)
  simp only [Expr.read_sub,slot_read] at v6 v5
  have e1 : (slot U 1).read x=value x [(4102,-5)] := rfl
  have e2 : (slot U 2).read x=value x [(66,-5), (73786976294838206466,2)] := rfl
  rw [wbar,v6,v5,←slot_read,←slot_read,e1,e2]
  simp only [poly,U,List.map_cons,List.map_nil,slotPoly,z,o,map_zero,map_one,zero_mul,
    zero_add,add_zero]
  ring

theorem D_eq : secD (poly x Y) (data x)=poly x D := by
  ext i
  by_cases hi : i<13
  · have e := Expr.eq_of_agrees x hx (List.all_eq_true.mp dslots i (List.mem_range.mpr hi))
    rw [slot_read,read_d] at e
    rw [secD,secW,sec_eq x hx,w_eq x hx]
    exact e.symm
  have t := secD_center (centered x (by decide) topY) (data x)
  rw [coeff_eq_zero_of_natDegree_lt (t.degree.trans_lt (by omega)),
    coeff_eq_zero_of_natDegree_lt ((centered x (by decide) topD).degree.trans_lt (by omega))]

theorem B_eq : secC (poly x Y) (data x)=poly x B := by
  ext i
  by_cases hi : i<9
  · have e := Expr.eq_of_agrees x hx (List.all_eq_true.mp bslots i (List.mem_range.mpr hi))
    rw [slot_read,read_b] at e
    rw [secC,cFactor,lowCorr,secV,secW,sec_eq x hx,w_eq x hx,v_eq x hx,←U_eq x hx]
    exact e.symm
  have t := secC_center (centered x (by decide) topY) (data x)
  rw [coeff_eq_zero_of_natDegree_lt (t.degree.trans_lt (by omega)),
    coeff_eq_zero_of_natDegree_lt ((centered x (by decide) topB).degree.trans_lt (by omega))]

theorem J_eq (i : ℕ) : (J i).read x=(secS (poly x Y) (data x)).coeff i := by
  rw [secS,secQuot,D_eq x hx,B_eq x hx,(division x hx (by decide) topD okD okQ div3).1,
    (division x hx (by decide) topB okB okH div4).2]
  exact value_diff x hx _ okB okH i

theorem Z_eq (i : ℕ) : (Z i).read x=(secR (poly x Y) (data x)).coeff i := by
  rw [secR,D_eq x hx,(division x hx (by decide) topD okD okQ div3).2]
  exact value_diff x hx _ okD okQ i

theorem R_eq (i : ℕ) : (R i).read x=(secRsub (poly x Y) (data x)).coeff i := by
  rw [R,Expr.read_sub,Expr.read_mul,Z_eq x hx,Z_eq x hx,slot_read,secRsub,secBeta,
    coeff_sub,coeff_C_mul,B_eq x hx]

#print axioms U_eq
#print axioms D_eq
#print axioms B_eq
#print axioms J_eq
#print axioms R_eq
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.FiniteLayer
