import FirstPeakTable
import BRowSectionUnique

/-! Solve the triangular section on the full residue chart a=b=0
and P₁₁=0. The two remainder variables are independent. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Small
open Polynomial OrderedB BRowBridge
open MF25.ReflectionSixthPacket MF25.ReflectionSixthPacket.Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 31000

def L (j : ℕ) := Expr.lit (diff 0 T V W j)
def P (j : ℕ) := Expr.lit (diff 0 M T V j)
def Z : Expr := .lit []
def u (i : ℕ) : Expr := .lit (atom i 0)

variable {K : Type} [Field K] [CharZero K] (x : ℕ → K)

def data (x : ℕ → K) : RowInput K :=
  ⟨0,0,x 1,x 2,x 7,0,x 3,0,x 4,x 5,x 6⟩

theorem zero_read : Z.read x=0 := rfl

theorem var_read {i : ℕ} (hi : i<42) : (u i).read x=x (i+1) := by
  change value x (atom i 0)=_
  rw [value_atom _ hi (by decide),pow_zero,one_mul]

theorem target : poly x Y=(X:K[X])^32 := by
  have hz : value x []=0 := rfl
  have ho : value x [(0,1)]=1 := (value_const x 1).trans (map_one _)
  simp only [poly,Y,List.map_cons,List.map_nil,slotPoly,hz,ho,map_zero,map_one,zero_mul,
    zero_add,add_zero]
  ring

variable (hx : x 0^(0+1)=0)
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

theorem section_eq : sectionT (poly x Y) (data x)=poly x T := by
  have z (p : Expr) (hp : Expr.agrees 0 p Z=true) : p.read x=0 :=
    (Expr.eq_of_agrees x hx hp).trans (zero_read _)
  have b (p : Expr) (i : ℕ) (hi : i<42) (hp : Expr.agrees 0 p (u i)=true) :
      p.read x=x (i+1) := (Expr.eq_of_agrees x hx hp).trans (var_read _ hi)
  refine section_agrees (centered x (by decide) topY) _
    ⟨centered x (by decide) topT,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [←slot_read]; exact z (slot T 10) (by decide +kernel)
  · rw [←slot_read]; exact z (slot T 9) (by decide +kernel)
  · rw [←slot_read]; exact b (slot T 8) 0 (by decide) (by decide +kernel)
  · rw [←slot_read]; exact z (slot T 4) (by decide +kernel)
  · rw [←slot_read]; exact z (slot T 0) (by decide +kernel)
  · rw [←readL x hx]; exact z (L 7) (by decide +kernel)
  · rw [←readL x hx]; exact b (L 6) 1 (by decide) (by decide +kernel)
  · rw [←readL x hx]; exact b (L 5) 6 (by decide) (by decide +kernel)
  · rw [←readP x hx,show (data x).x=0 from rfl,zero_mul]
    exact z (P 11) (by decide +kernel)
  · rw [←readP x hx]; exact z (P 10) (by decide +kernel)
  · rw [←readP x hx,show (data x).x=0 from rfl,mul_zero,zero_mul]
    exact z (P 9) (by decide +kernel)

theorem read_leaders :
    let Y₀ := (X:K[X])^32
    let T₀ := sectionT Y₀ (data x)
    (lOf Y₀ T₀).coeff 3=0 ∧ (wOf Y₀ T₀).coeff 1=0 ∧ (wOf Y₀ T₀).coeff 2=0 ∧
      (pOf Y₀ T₀).coeff 7=algebraMap ℚ K (2/3)*x 2*x 7 ∧
      (pOf Y₀ T₀).coeff 6=2*x 1^2*x 2+algebraMap ℚ K (1/3)*x 7^2 := by
  have z (p : Expr) (hp : Expr.agrees 0 p Z=true) : p.read x=0 :=
    (Expr.eq_of_agrees x hx hp).trans (zero_read _)
  have e := Expr.eq_of_agrees x hx (by decide +kernel :
    Expr.agrees 0 (P 7) (num (2/3)*u 1*u 6)=true)
  have f := Expr.eq_of_agrees x hx (by decide +kernel :
    Expr.agrees 0 (P 6) (num 2*(u 0*u 0)*u 1+num (1/3)*(u 6*u 6))=true)
  have a : (u 0).read x=x 1 := var_read x (by decide : 0<42)
  have b : (u 1).read x=x 2 := var_read x (by decide : 1<42)
  have c : (u 6).read x=x 7 := var_read x (by decide : 6<42)
  simp only [Expr.read_add,Expr.read_mul,a,b,c,num_read,map_ofNat] at e f
  dsimp only
  rw [←target x,section_eq x hx,w_eq x hx,←readL x hx,←slot_read,←slot_read,
    ←readP x hx,←readP x hx,pow_two,pow_two]
  exact ⟨z (L 3) (by decide +kernel),z (slot W 1) (by decide +kernel),
    z (slot W 2) (by decide +kernel),e,f⟩

#print axioms target
#print axioms v_eq
#print axioms w_eq
#print axioms section_eq
#print axioms read_leaders
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Small
