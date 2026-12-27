import FirstPeakPoleLayerProgram
import BRowScheme
import SixthBranchFreeSection
import FirstPeakLayerPull

/-! The weighted input recovers the exact ordered prefix over any rational algebra with the specified nilpotence. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer.Calc
open MF25.ReflectionSixthPacket Source.Calc RatJet
open MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 68000000
set_option maxRecDepth 98000
open Polynomial OrderedB BRowBridge Source
variable {A : Type} [CommRing A] [Algebra ℚ A] (v : ℕ → A)
def data : RowInput A :=
  ⟨a.read v,b.read v,(sym 2 1).read v,1,g.read v,x.read v,
    t.read v,u.read v,0,s.read v,r.read v⟩

def eH := slot V 3-slot V 6*slot W 1-slot V 5*slot W 2+num 2*slot W 2*slot W 1
def eP := x*eH

variable [Nontrivial A] (hx : v 0^(11+1)=0)
include hx

theorem v_eq : vOf (poly v Y) (poly v T)=poly v V := by
  rw [vOf,(division v hx (by decide) topT okT okM div0).1,
    (division v hx (by decide) topT okT okV div1).1]

theorem w_eq : wOf (poly v Y) (poly v T)=poly v W := by
  rw [wOf,v_eq v hx,(division v hx (by decide) topV okV okW div2).1]

theorem readL (j : ℕ) : (l j).read v=(lOf (poly v Y) (poly v T)).coeff j := by
  rw [lOf,v_eq v hx,(division v hx (by decide) topV okV okW div2).2]
  exact value_diff v hx _ okV okW j

theorem readP (j : ℕ) : (p j).read v=(pOf (poly v Y) (poly v T)).coeff j := by
  rw [pOf,(division v hx (by decide) topT okT okM div0).1,
    (division v hx (by decide) topT okT okV div1).2]
  exact value_diff v hx _ okT okV j

theorem recover_prefix : prefixT (poly v Y) (data v) (eP.read v)=poly v T := by
  have z (p : Expr) (hp : Expr.agrees 11 p nul=true) : p.read v=0 :=
    (Expr.eq_of_agrees v hx hp).trans (by rfl)
  refine free_eq (centered v (by decide) topY) _ _
    ⟨centered v (by decide) topT,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [←slot_read]
    exact Expr.eq_of_agrees v hx (by decide +kernel : Expr.agrees 11 (slot T 10) a=true)
  · rw [←slot_read]
    exact Expr.eq_of_agrees v hx (by decide +kernel : Expr.agrees 11 (slot T 9) b=true)
  · rw [←slot_read]
    exact Expr.eq_of_agrees v hx (by decide +kernel : Expr.agrees 11 (slot T 8) (sym 2 1)=true)
  · rw [←slot_read];exact z (slot T 4) (by decide +kernel)
  · rw [←slot_read];exact z (slot T 0) (by decide +kernel)
  · rw [←readL v hx];exact z (l 7) (by decide +kernel)
  · rw [←readL v hx]
    exact (Expr.eq_of_agrees v hx (by decide +kernel : Expr.agrees 11 (l 6) (num 1)=true)).trans
      ((num_read _ _).trans (map_one _))
  · rw [←readL v hx]
    exact Expr.eq_of_agrees v hx (by decide +kernel : Expr.agrees 11 (l 5) g=true)
  · rw [←readP v hx]
    exact Expr.eq_of_agrees v hx (by decide +kernel : Expr.agrees 11 (p 11) eP=true)
  · rw [←readP v hx];exact z (p 10) (by decide +kernel)
  · rw [←readP v hx,v_eq v hx,←slot_read]
    exact Expr.eq_of_agrees v hx (by decide +kernel :
      Expr.agrees 11 (p 9) (slot V 6*eP)=true)

theorem sec_eq : sectionT (poly v Y) (data v)=poly v T := by
  have hread : eH.read v=hOf (poly v Y) (poly v T) := by
    simp only [eH,Expr.read_add,Expr.read_sub,Expr.read_mul,slot_read,num_read,
      ←v_eq v hx,←w_eq v hx,map_ofNat]
    rfl
  have g := prefix_h (centered v (by decide) topY) (data v) (eP.read v)
  rw [recover_prefix v hx] at g
  have q : eP.read v=(data v).x*hOf (poly v Y) (T3 (poly v Y) (data v)) := by
    rw [eP,Expr.read_mul,hread,g]
    rfl
  rw [←recovers_section,←q,recover_prefix v hx]

#print axioms recover_prefix
#print axioms sec_eq
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer.Calc

/-! Read the quartic correction and both monic divisors directly, including the independent constant of the octic. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer.Calc
open MF25.ReflectionSixthPacket Source.Calc RatJet
open MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 68000000
set_option maxRecDepth 98000
open Polynomial OrderedB BRowBridge
variable {A : Type} [CommRing A] [Algebra ℚ A] (v : ℕ → A)
def Dst (i : ℕ) := slot T i+t*slot W i+(if i=2 then s else nul)+
    (if i=1 then r else nul)+(if i=0 then nul else nul)
def Bslot (i : ℕ) := slot V i-(x*slot U i+(if i=0 then u else nul))

theorem dslots : (List.range 13).all (fun i => Expr.agrees 11 (slot D i) (Dst i))=true :=
  by decide +kernel
theorem bslots : (List.range 9).all (fun i => Expr.agrees 11 (slot B i) (Bslot i))=true :=
  by decide +kernel

theorem read_zero (v : ℕ → A) : nul.read v=0 := rfl
theorem read_if (b : Prop) [Decidable b] (p q : Expr) :
    (if b then p else q).read v=if b then p.read v else q.read v := by split <;> rfl

theorem read_d (i : ℕ) :
    (Dst i).read v=(dFactor (poly v T) (poly v W) (data v).t (data v).c
      (data v).s (data v).r).coeff i := by
  rw [dFactor,coeff_add,coeff_add,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul_X_pow,
    coeff_C_mul,coeff_X,coeff_C]
  simp only [Dst,Expr.read_add,Expr.read_mul,slot_read,read_if,read_zero]
  rw [mul_ite,mul_one,mul_zero]
  rfl

theorem read_b (i : ℕ) :
    (Bslot i).read v=(poly v V-(C (data v).x*poly v U+C (data v).u)).coeff i := by
  simp only [Bslot,Expr.read_sub,Expr.read_add,Expr.read_mul,slot_read,read_if,read_zero,
    coeff_sub,coeff_add,coeff_C_mul,coeff_C]
  rfl

variable [Nontrivial A] (hx : v 0^(11+1)=0)
include hx

omit [Nontrivial A] in
theorem U_eq : poly v U=wbar (poly v V) (poly v W) := by
  have o : value v [(0,1)]=1 := (value_const v 1).trans (map_one _)
  have z : value v []=0 := rfl
  have v6 := Expr.eq_of_agrees v hx (by decide +kernel :
    Expr.agrees 11 (slot V 6-slot W 2) (slot U 2)=true)
  have v5 := Expr.eq_of_agrees v hx (by decide +kernel :
    Expr.agrees 11 (slot V 5-slot W 1) (slot U 1)=true)
  simp only [Expr.read_sub,slot_read] at v6 v5
  have e1 : (slot U 1).read v=value v [(79228162514264337593543954438,-5)] := rfl
  have e2 : (slot U 2).read v=value v [(66,-5), (73786976294838206466,-4/3), (4722366482869645213698,5/3)] := rfl
  rw [wbar,v6,v5,←slot_read,←slot_read,e1,e2]
  simp only [poly,U,List.map_cons,List.map_nil,slotPoly,z,o,map_zero,map_one,zero_mul,
    zero_add,add_zero]
  ring

theorem D_eq : secD (poly v Y) (data v)=poly v D := by
  ext i
  by_cases hi : i<13
  · have e := Expr.eq_of_agrees v hx (List.all_eq_true.mp dslots i (List.mem_range.mpr hi))
    rw [slot_read,read_d] at e
    rw [secD,secW,sec_eq v hx,w_eq v hx]
    exact e.symm
  have t := secD_center (centered v (by decide) topY) (data v)
  rw [coeff_eq_zero_of_natDegree_lt (t.degree.trans_lt (by omega)),
    coeff_eq_zero_of_natDegree_lt ((centered v (by decide) topD).degree.trans_lt (by omega))]

theorem B_eq : secC (poly v Y) (data v)=poly v B := by
  ext i
  by_cases hi : i<9
  · have e := Expr.eq_of_agrees v hx (List.all_eq_true.mp bslots i (List.mem_range.mpr hi))
    rw [slot_read,read_b] at e
    rw [secC,cFactor,lowCorr,secV,secW,sec_eq v hx,w_eq v hx,v_eq v hx,←U_eq v hx]
    exact e.symm
  have t := secC_center (centered v (by decide) topY) (data v)
  rw [coeff_eq_zero_of_natDegree_lt (t.degree.trans_lt (by omega)),
    coeff_eq_zero_of_natDegree_lt ((centered v (by decide) topB).degree.trans_lt (by omega))]

theorem J_eq (i : ℕ) : (small i).read v=(secS (poly v Y) (data v)).coeff i := by
  rw [secS,secQuot,D_eq v hx,B_eq v hx,(division v hx (by decide) topD okD okQ div3).1,
    (division v hx (by decide) topB okB okH div4).2]
  exact value_diff v hx _ okB okH i

theorem Z_eq (i : ℕ) : (rem i).read v=(secR (poly v Y) (data v)).coeff i := by
  rw [secR,D_eq v hx,(division v hx (by decide) topD okD okQ div3).2]
  exact value_diff v hx _ okD okQ i


#print axioms dslots
#print axioms bslots
#print axioms U_eq
#print axioms D_eq
#print axioms B_eq
#print axioms J_eq
#print axioms Z_eq
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer.Calc

/-! The actual target is represented through order eleven, with an uncommitted odd coefficient. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer.Calc
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 58000000
set_option maxRecDepth 86000
def targetIndex (i : ℕ) :=
  if i=30 then 11 else if i=29 then 16 else if i=28 then 13 else if i=27 then 12 else
  if i=26 then 15 else if i=25 then 14 else if i<19 then 23+i else 41-i

def exprLabel (j : ℕ) :=
  if j=29 then W29 else if j%2=0 then sym (targetIndex j-1) (32-j)
    else W29*sym (targetIndex j-1) (29-j)

theorem target_check : (List.range 31).all
    (fun i => Expr.agrees 11 (slot Y i) (exprLabel i))=true := by decide +kernel

variable {A : Type} [CommRing A] (v : ℕ → A)

def labels (j : Fin 31) :=
  if j.val=29 then v 0^3*v 16 else if j.val%2=0 then v 0^(32-j.val)*v (targetIndex j.val)
    else v 0^3*v 16*(v 0^(29-j.val)*v (targetIndex j.val))

variable [Algebra ℚ A]
theorem sym_eq (i k : ℕ) (hi : i<42) (hk : k<64) :
    (sym i k).read v=v 0^k*v (i+1) := value_atom _ hi hk

theorem label_eq (j : Fin 31) : (exprLabel j.val).read v=labels v j := by
  have t : 0<targetIndex j.val ∧ targetIndex j.val<42 := by
    unfold targetIndex
    split_ifs <;> omega
  have s (k : ℕ) (h : k<64) : (sym (targetIndex j.val-1) k).read v=v 0^k*v (targetIndex j.val) :=
    (sym_eq v _ k (by omega) h).trans (by rw [Nat.sub_add_cancel t.1])
  have m : W29.read v=v 0^3*v 16 := sym_eq v 15 3 (by decide) (by decide)
  rw [exprLabel,labels]
  split
  · exact m
  split
  · exact s _ (by omega)
  rw [Expr.read_mul,m,s _ (by omega)]

theorem projected_target [Nontrivial A] (hv : v 0^(11+1)=0) :
    poly v Y=NormalB.target (labels v) := by
  rw [←NormalB.centered_series (centered v (by decide) topY)]
  apply congrArg NormalB.target
  funext j
  change (poly v Y).coeff j.val=_
  rw [←slot_read,Expr.eq_of_agrees v hv
      (List.all_eq_true.mp target_check j.val (List.mem_range.mpr j.isLt)),label_eq]

omit [Algebra ℚ A] in
theorem labels_map {B : Type} [CommRing B] (φ : A →+* B) :
    φ ∘ labels v=labels (φ ∘ v) := by
  funext i
  by_cases e : i.val=29 <;> by_cases k : i.val%2=0 <;> simp [labels,e,k]

#print axioms target_check
#print axioms projected_target
#print axioms labels_map
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer.Calc
