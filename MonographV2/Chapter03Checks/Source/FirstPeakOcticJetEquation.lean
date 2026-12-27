import FirstPeakOcticJetOps
import BRowScheme
import SixthBranchFreeSection
import FirstPeakLayerPull
import BRowNaturalFull
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! The weighted input recovers the exact ordered prefix over any rational algebra with the specified nilpotence. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open MF25.ReflectionSixthPacket Source.Calc RatJet
open MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 12500000
set_option maxRecDepth 48000
open Polynomial OrderedB BRowBridge Source
variable {A : Type} [CommRing A] [Algebra ℚ A] (x : ℕ → A)
theorem read_zero (v : ℕ → A) : nilE.read v=0 := rfl

def data : RowInput A :=
  ⟨Ast.read x,Bst.read x,1,(letter 3).read x,Gst.read x,Xst.read x,
    Tst.read x,Ust.read x,Cst.read x,Sst.read x,Rst.read x⟩

def eH := slot V 3-slot V 6*slot W 1-slot V 5*slot W 2+num 2*slot W 2*slot W 1
def eP := Xst*eH

variable [Nontrivial A] (hx : x 0^(4+1)=0)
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
  have z (p : Expr) (hp : Expr.agrees 4 p nilE=true) : p.read x=0 :=
    (Expr.eq_of_agrees x hx hp).trans (read_zero _)
  refine free_eq (centered x (by decide) topY) _ _
    ⟨centered x (by decide) topT,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [←slot_read]
    exact Expr.eq_of_agrees x hx (by decide +kernel : Expr.agrees 4 (slot T 10) Ast=true)
  · rw [←slot_read]
    exact Expr.eq_of_agrees x hx (by decide +kernel : Expr.agrees 4 (slot T 9) Bst=true)
  · rw [←slot_read]
    exact (Expr.eq_of_agrees x hx (by decide +kernel : Expr.agrees 4 (slot T 8) (num 1)=true)).trans
      ((num_read _ _).trans (map_one _))
  · rw [←slot_read];exact z (slot T 4) (by decide +kernel)
  · rw [←slot_read];exact z (slot T 0) (by decide +kernel)
  · rw [←readL x hx];exact z (L 7) (by decide +kernel)
  · rw [←readL x hx]
    exact Expr.eq_of_agrees x hx (by decide +kernel : Expr.agrees 4 (L 6) (letter 3)=true)
  · rw [←readL x hx]
    exact Expr.eq_of_agrees x hx (by decide +kernel : Expr.agrees 4 (L 5) Gst=true)
  · rw [←readP x hx]
    exact Expr.eq_of_agrees x hx (by decide +kernel : Expr.agrees 4 (P 11) eP=true)
  · rw [←readP x hx];exact z (P 10) (by decide +kernel)
  · rw [←readP x hx,v_eq x hx,←slot_read]
    exact Expr.eq_of_agrees x hx (by decide +kernel :
      Expr.agrees 4 (P 9) (slot V 6*eP)=true)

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
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet

/-! Read the quartic correction and both monic divisors directly, including the independent constant of the octic. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open MF25.ReflectionSixthPacket Source.Calc RatJet
open MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 12500000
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

variable [Nontrivial A] (hx : x 0^(4+1)=0)
include hx

omit [Nontrivial A] in
theorem U_eq : poly x U=wbar (poly x V) (poly x W) := by
  have o : value x [(0,1)]=1 := (value_const x 1).trans (map_one _)
  have z : value x []=0 := rfl
  have v6 := Expr.eq_of_agrees x hx (by decide +kernel :
    Expr.agrees 4 (slot V 6-slot W 2) (slot U 2)=true)
  have v5 := Expr.eq_of_agrees x hx (by decide +kernel :
    Expr.agrees 4 (slot V 5-slot W 1) (slot U 1)=true)
  simp only [Expr.read_sub,slot_read] at v6 v5
  have e1 : (slot U 1).read x=value x [(20769187434139310514121985316884481,-5), (20769187434144032880604854962094081,1/8)] := rfl
  have e2 : (slot U 2).read x=value x [(65,-5), (73786976294838206465,1/8)] := rfl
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
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet

/-! The recentered ordered equations before reduction. The row combinations, including the correction in the last row, commute with all homomorphisms of nontrivial rational algebras. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

open FiniteLayer (expr_map)
variable {A F : Type} [CommRing A] [CommRing F] [Algebra ℚ A] [Algebra ℚ F]
def labels (x : ℕ → A) (i : Fin 31) := (Yst i.val).read x

def adjusted (y w : A) (r : Fin 11 → A) : ℕ → A
  | 0 => r 0
  | 1 => r 1
  | 2 => r 2
  | 3 => r 3-algebraMap ℚ A (1/8)*(w*r 1+y*r 2)
  | 4 => r 4
  | 5 => r 5
  | 6 => r 6
  | 7 => r 7-algebraMap ℚ A (1/4)*(w*r 5+y*r 6)
  | 8 => r 8
  | 9 => r 9
  | 10 => r 10-algebraMap ℚ A (1/8)*(w*r 8+y*r 9)
  | _ => 0

theorem adjust_map (φ : A →ₐ[ℚ] F) (y w : A) (r : Fin 11 → A) (i : Fin 11) :
    φ (adjusted y w r i.val)=adjusted (φ y) (φ w) (φ ∘ r) i.val := by
  fin_cases i <;> simp [adjusted,φ.commutes]

theorem adjust_zero (y w : A) (r : Fin 11 → A) (h : ∀ i, r i=0) (i : Fin 11) :
    adjusted y w r i.val=0 := by
  fin_cases i <;> simp [adjusted,h]

variable [Nontrivial A] [Nontrivial F]
def exactRow (x : ℕ → A) (i : Fin 11) :=
  adjusted (inputAt x 11) (inputAt x 12)
    (rows (NormalB.target (labels x)) (data x)) i.val

theorem natural (φ : A →ₐ[ℚ] F) (x : ℕ → A) (i : Fin 11) :
    φ (exactRow x i)=exactRow (φ ∘ x) i := by
  have y : φ.toRingHom ∘ labels x=labels (φ ∘ x) := funext fun _ => expr_map φ x _
  have w : mapInput φ (data x)=data (φ ∘ x) := by
    simp only [mapInput,data,expr_map,map_one]
  rw [exactRow,adjust_map,rows_map φ (NormalB.target_top _),NormalB.target_map,y,w]
  simp only [inputAt,expr_map] <;> rfl

theorem label_target (x : ℕ → A) (hx : x 0^(4+1)=0) :
    poly x Y=NormalB.target (labels x) := by
  rw [←NormalB.centered_series (centered x (by decide) topY)]
  apply congrArg NormalB.target
  funext j
  change (poly x Y).coeff j.val=_
  rw [←slot_read,labels]
  exact Expr.eq_of_agrees x hx
    (List.all_eq_true.mp yslots j.val (List.mem_range.mpr (by omega)))

theorem read_row (x : ℕ → A) (hx : x 0^(4+1)=0) (i : Fin 11) :
    (eqn i.val).read x=exactRow x i := by
  rw [exactRow,←label_target x hx]
  fin_cases i <;>
    simp only [eqn,line,adjusted,Expr.read_sub,Expr.read_mul,
      Expr.read_add,J_eq x hx,R_eq x hx,num_read] <;> rfl

def error (x : ℕ → A) (i : Fin 11) (main rest : Terms) :=
  exactRow x i-(sumTerms main+sumTerms rest).read x

theorem change_ring (φ : A →ₐ[ℚ] F) (x : ℕ → A) (i : Fin 11) (main rest : Terms) :
    φ (error x i main rest)=error (φ ∘ x) i main rest := by
  rw [error,map_sub,natural,expr_map,error]

theorem precision (x : ℕ → A) (i : Fin 11) {main rest : Terms}
    (hc : Expr.agrees 4 (eqn i.val) (sumTerms main+sumTerms rest)=true) :
    x 0^5 ∣ error x i main rest := by
  let I : Ideal A := Ideal.span {x 0^5}
  let φ : A →ₐ[ℚ] A ⧸ I := Ideal.Quotient.mkₐ ℚ I
  have ker (r : A) : φ r=0 ↔ x 0^5 ∣ r := Ideal.Quotient.eq_zero_iff_dvd _ _
  apply (ker _).mp
  by_cases h : Nontrivial (A ⧸ I)
  · let _ := h
    have z : (φ ∘ x) 0^(4+1)=0 := by
      change φ (x 0)^5=0
      rw [←map_pow]
      exact (ker _).mpr dvd_rfl
    rw [change_ring,error,←read_row _ z]
    exact sub_eq_zero.mpr (Expr.eq_of_agrees _ z hc)
  let _ := not_nontrivial_iff_subsingleton.mp h
  exact Subsingleton.elim _ _

#print axioms adjust_map
#print axioms adjust_zero
#print axioms natural
#print axioms read_row
#print axioms change_ring
#print axioms precision
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
