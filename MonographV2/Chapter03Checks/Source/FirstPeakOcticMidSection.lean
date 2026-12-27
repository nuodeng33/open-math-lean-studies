import FirstPeakOcticMidOps
import BRowScheme
import SixthBranchFreeSection

/-! Use the exact identity xH = eta before projection. The first equation then remains valid even if x is not integral. Remove only the free divisor constant from the next two rows. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 42000000
set_option maxRecDepth 85000

def highLinear :=
    num (-120)*(letter 1)*(letter 2)+
    num (100)*(letter 1)*(letter 1)*(letter 1)*(letter 2)+
    num (-20)*(letter 2)*(letter 2)*(letter 2)+
    num (75/2)*(letter 1)*(letter 1)*(letter 2)*(letter 11)+
    num (-225/16)*(letter 1)*(letter 2)*(letter 11)*(letter 11)+
    num (-35/128)*(letter 2)*(letter 11)*(letter 11)*(letter 11)+
    num (5/2)*(letter 1)*(letter 1)*(letter 1)*(letter 12)+
    num (-7/128)*(letter 1)*(letter 11)*(letter 11)*(letter 12)+
    num (-7/512)*(letter 11)*(letter 11)*(letter 11)*(letter 12)+
    num (7/16)*(letter 2)*(letter 12)*(letter 12)+
    num (7/64)*(letter 12)*(letter 12)*(letter 12)+
    num (-1)*(letter 13)+
    num (3/2)*(letter 1)*(letter 1)*(letter 13)+
    num (9/8)*(letter 1)*(letter 11)*(letter 13)+
    num (27/128)*(letter 11)*(letter 11)*(letter 13)+
    num (45)*(letter 1)*(letter 2)*(letter 14)+
    num (7/8)*(letter 2)*(letter 11)*(letter 14)+
    num (7/8)*(letter 1)*(letter 12)*(letter 14)+
    num (21/64)*(letter 11)*(letter 12)*(letter 14)+
    num (-1)*(letter 1)*(letter 15)+
    num (-3/8)*(letter 11)*(letter 15)+
    num (-1)*(letter 2)*(letter 16)+
    num (-3/8)*(letter 12)*(letter 16)+
    num (1/2)*(letter 17)

def corrected : ℕ → Expr
  | 0 => lead*eqn 0-(Xst*lead-letter 42)*
      (highLinear-num (1/6)*(num 2*Xst*lead+letter 42))
  | 1 => eqn 1-letter 3*Ust
  | 2 => eqn 2-letter 4*Ust
  | 3 => eqn 3-num (1/3)*Tst*(Xst*lead-letter 42)
  | 11 => eqn 0
  | 12 => eqn 1
  | 13 => eqn 2
  | j => eqn j

variable {K : Type} [Field K] [CharZero K] {x : ℕ → K}
def removed (x : ℕ → K) (i : ℕ) : K :=
  if i=1 then x 3*x 7 else if i=2 then x 4*x 7 else 0

omit [CharZero K] in
theorem empty_removed (x : ℕ → K) (i : ℕ) (h : i≠1) (k : i≠2) : removed x i=0 := by
  rw [removed,ite_eq_right h,ite_eq_right k]

theorem zero_corrected (h : HighInput x) (u : ∀ i : Fin 11, (eqn i.val).read x=0)
    (i : Fin 14) : (corrected i.val).read x= -removed x i.val := by
  have t : Xst.read x*lead.read x-(letter 42).read x=0 := sub_eq_zero.mpr (Eq.symm h)
  have E (j : ℕ) (e : j<11) : (eqn j).read x=0 := u ⟨j,e⟩
  fin_cases i
  · change (corrected 0).read x= -removed x 0
    rw [corrected,Expr.read_sub,Expr.read_mul,E 0 (by decide),Expr.read_mul,
      Expr.read_sub,Expr.read_mul,t,mul_zero,zero_mul,sub_zero,
      empty_removed x 0 (by decide) (by decide),neg_zero]
  · change (corrected 1).read x= -removed x 1
    rw [corrected,Expr.read_sub,E 1 (by decide),Expr.read_mul,Ust,
      letter_read x 3 (by decide) (by decide),letter_read x 7 (by decide) (by decide),
      zero_sub,removed,ite_eq_left rfl]
  · change (corrected 2).read x= -removed x 2
    rw [corrected,Expr.read_sub,E 2 (by decide),Expr.read_mul,Ust,
      letter_read x 4 (by decide) (by decide),letter_read x 7 (by decide) (by decide),
      zero_sub,removed,ite_eq_right (by decide),ite_eq_left rfl]
  · change (corrected 3).read x= -removed x 3
    rw [corrected,Expr.read_sub,E 3 (by decide),Expr.read_mul,Expr.read_sub,Expr.read_mul,
      Expr.read_mul,t,mul_zero,sub_zero,empty_removed x 3 (by decide) (by decide),neg_zero]
  · change (eqn 4).read x= -removed x 4
    rw [E 4 (by decide),empty_removed x _ (by decide) (by decide),neg_zero]
  · change (eqn 5).read x= -removed x 5
    rw [E 5 (by decide),empty_removed x _ (by decide) (by decide),neg_zero]
  · change (eqn 6).read x= -removed x 6
    rw [E 6 (by decide),empty_removed x _ (by decide) (by decide),neg_zero]
  · change (eqn 7).read x= -removed x 7
    rw [E 7 (by decide),empty_removed x _ (by decide) (by decide),neg_zero]
  · change (eqn 8).read x= -removed x 8
    rw [E 8 (by decide),empty_removed x _ (by decide) (by decide),neg_zero]
  · change (eqn 9).read x= -removed x 9
    rw [E 9 (by decide),empty_removed x _ (by decide) (by decide),neg_zero]
  · change (eqn 10).read x= -removed x 10
    rw [E 10 (by decide),empty_removed x _ (by decide) (by decide),neg_zero]
  · change (eqn 0).read x= -removed x 11
    rw [E 0 (by decide),empty_removed x _ (by decide) (by decide),neg_zero]
  · change (eqn 1).read x= -removed x 12
    rw [E 1 (by decide),empty_removed x _ (by decide) (by decide),neg_zero]
  · change (eqn 2).read x= -removed x 13
    rw [E 2 (by decide),empty_removed x _ (by decide) (by decide),neg_zero]

#print axioms empty_removed
#print axioms zero_corrected
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid

/-! The exact monic prefix is recovered from the recentered data before reduction. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid
open MF25.ReflectionSixthPacket Source.Calc RatJet
open MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
open Polynomial OrderedB BRowBridge Source
variable {A : Type} [CommRing A] [Algebra ℚ A] (x : ℕ → A)
theorem read_zero (v : ℕ → A) : nilE.read v=0 := rfl

def data : RowInput A :=
  ⟨Ast.read x,Bst.read x,1,(letter 3).read x,Gst.read x,Xst.read x,
    Tst.read x,Ust.read x,Cst.read x,Sst.read x,Rst.read x⟩

def eH := slot V 3-slot V 6*slot W 1-slot V 5*slot W 2+num 2*slot W 2*slot W 1
def eP := entryWord

variable [Nontrivial A] (hx : x 0^(0+1)=0)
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
  have z (p : Expr) (hp : Expr.agrees 0 p nilE=true) : p.read x=0 :=
    (Expr.eq_of_agrees x hx hp).trans (read_zero _)
  refine free_eq (centered x (by decide) topY) _ _
    ⟨centered x (by decide) topT,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [←slot_read]
    exact Expr.eq_of_agrees x hx (by decide +kernel : Expr.agrees 0 (slot T 10) Ast=true)
  · rw [←slot_read]
    exact Expr.eq_of_agrees x hx (by decide +kernel : Expr.agrees 0 (slot T 9) Bst=true)
  · rw [←slot_read]
    exact (Expr.eq_of_agrees x hx (by decide +kernel : Expr.agrees 0 (slot T 8) (num 1)=true)).trans
      ((num_read _ _).trans (map_one _))
  · rw [←slot_read];exact z (slot T 4) (by decide +kernel)
  · rw [←slot_read];exact z (slot T 0) (by decide +kernel)
  · rw [←readL x hx];exact z (L 7) (by decide +kernel)
  · rw [←readL x hx]
    exact Expr.eq_of_agrees x hx (by decide +kernel : Expr.agrees 0 (L 6) (letter 3)=true)
  · rw [←readL x hx]
    exact Expr.eq_of_agrees x hx (by decide +kernel : Expr.agrees 0 (L 5) Gst=true)
  · rw [←readP x hx]
    exact Expr.eq_of_agrees x hx (by decide +kernel : Expr.agrees 0 (P 11) eP=true)
  · rw [←readP x hx];exact z (P 10) (by decide +kernel)
  · rw [←readP x hx,v_eq x hx,←slot_read]
    exact Expr.eq_of_agrees x hx (by decide +kernel :
      Expr.agrees 0 (P 9) (slot V 6*eP)=true)

variable (hz : HighInput x)
include hz
theorem sec_eq : sectionT (poly x Y) (data x)=poly x T := by
  have v : eH.read x=hOf (poly x Y) (poly x T) := by
    simp only [eH,Expr.read_add,Expr.read_sub,Expr.read_mul,slot_read,num_read,
      ←v_eq x hx,←w_eq x hx,map_ofNat]
    rfl
  have g := prefix_h (centered x (by decide) topY) (data x) (eP.read x)
  rw [recover_prefix x hx] at g
  have k := Expr.eq_of_agrees x hx (by decide +kernel : Expr.agrees 0 (num 3*eH) lead=true)
  have h := hz
  unfold HighInput at h
  rw [Expr.read_mul,←k,Expr.read_mul,num_read,v,g] at h
  have y : algebraMap ℚ A (1/3)*algebraMap ℚ A 3=1 := by rw [←map_mul];norm_num
  have q : eP.read x=(data x).x*hOf (poly x Y) (T3 (poly x Y) (data x)) := by
    rw [eP,entryWord,Expr.read_mul,num_read,h]
    change algebraMap ℚ A (1/3)*((data x).x*(algebraMap ℚ A 3*hOf (poly x Y)
      (T3 (poly x Y) (data x))))=_
    linear_combination ((data x).x*hOf (poly x Y) (T3 (poly x Y) (data x)))*y
  rw [←recovers_section,←q,recover_prefix x hx]

#print axioms recover_prefix
#print axioms sec_eq
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid

/-! Read the quartic correction and both monic divisors directly, including the independent constant of the octic. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid
open MF25.ReflectionSixthPacket Source.Calc RatJet
open MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 25000000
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

variable [Nontrivial A] (hx : x 0^(0+1)=0)
include hx

omit [Nontrivial A] in
theorem U_eq : poly x U=wbar (poly x V) (poly x W) := by
  have o : value x [(0,1)]=1 := (value_const x 1).trans (map_one _)
  have z : value x []=0 := rfl
  have v6 := Expr.eq_of_agrees x hx (by decide +kernel :
    Expr.agrees 0 (slot V 6-slot W 2) (slot U 2)=true)
  have v5 := Expr.eq_of_agrees x hx (by decide +kernel :
    Expr.agrees 0 (slot V 5-slot W 1) (slot U 1)=true)
  simp only [Expr.read_sub,slot_read] at v6 v5
  have e1 : (slot U 1).read x=value x [(4096,-5),(4722366482869645213696,1/8)] := rfl
  have e2 : (slot U 2).read x=value x [(64,-5),(73786976294838206464,1/8)] := rfl
  rw [wbar,v6,v5,←slot_read,←slot_read,e1,e2]
  simp only [poly,U,List.map_cons,List.map_nil,slotPoly,z,o,map_zero,map_one,zero_mul,
    zero_add,add_zero]
  ring

variable (hz : HighInput x)
include hz
theorem D_eq : secD (poly x Y) (data x)=poly x D := by
  ext i
  by_cases hi : i<13
  · have e := Expr.eq_of_agrees x hx (List.all_eq_true.mp dslots i (List.mem_range.mpr hi))
    rw [slot_read,read_d] at e
    rw [secD,secW,sec_eq x hx hz,w_eq x hx]
    exact e.symm
  have t := secD_center (centered x (by decide) topY) (data x)
  rw [coeff_eq_zero_of_natDegree_lt (t.degree.trans_lt (by omega)),
    coeff_eq_zero_of_natDegree_lt ((centered x (by decide) topD).degree.trans_lt (by omega))]

theorem B_eq : secC (poly x Y) (data x)=poly x B := by
  ext i
  by_cases hi : i<9
  · have e := Expr.eq_of_agrees x hx (List.all_eq_true.mp bslots i (List.mem_range.mpr hi))
    rw [slot_read,read_b] at e
    rw [secC,cFactor,lowCorr,secV,secW,sec_eq x hx hz,w_eq x hx,v_eq x hx,←U_eq x hx]
    exact e.symm
  have t := secC_center (centered x (by decide) topY) (data x)
  rw [coeff_eq_zero_of_natDegree_lt (t.degree.trans_lt (by omega)),
    coeff_eq_zero_of_natDegree_lt ((centered x (by decide) topB).degree.trans_lt (by omega))]

theorem J_eq (i : ℕ) : (J i).read x=(secS (poly x Y) (data x)).coeff i := by
  rw [secS,secQuot,D_eq x hx hz,B_eq x hx hz,(division x hx (by decide) topD okD okQ div3).1,
    (division x hx (by decide) topB okB okH div4).2]
  exact value_diff x hx _ okB okH i

theorem Z_eq (i : ℕ) : (Z i).read x=(secR (poly x Y) (data x)).coeff i := by
  rw [secR,D_eq x hx hz,(division x hx (by decide) topD okD okQ div3).2]
  exact value_diff x hx _ okD okQ i

theorem R_eq (i : ℕ) : (R i).read x=(secRsub (poly x Y) (data x)).coeff i := by
  rw [R,Expr.read_sub,Expr.read_mul,Z_eq x hx hz,Z_eq x hx hz,slot_read,secRsub,secBeta,
    coeff_sub,coeff_C_mul,B_eq x hx hz]

#print axioms U_eq
#print axioms D_eq
#print axioms B_eq
#print axioms J_eq
#print axioms R_eq
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid
