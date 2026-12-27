import FirstPeakTiedTable
import BRowSectionUnique

/-! Identify the monic section and its first three quotients with the tied chart. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Tie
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
  ⟨1,x 1,x 2,x 3,x 4,0,x 5,0,0,0,0⟩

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
  · rw [←slot_read]
    exact (Expr.eq_of_agrees x hx (by decide +kernel :
      Expr.agrees 0 (slot T 10) (num 1)=true)).trans ((num_read _ _).trans (map_one _))
  · rw [←slot_read]; exact b (slot T 9) 0 (by decide) (by decide +kernel)
  · rw [←slot_read]; exact b (slot T 8) 1 (by decide) (by decide +kernel)
  · rw [←slot_read]; exact z (slot T 4) (by decide +kernel)
  · rw [←slot_read]; exact z (slot T 0) (by decide +kernel)
  · rw [←readL x hx]; exact z (L 7) (by decide +kernel)
  · rw [←readL x hx]; exact b (L 6) 2 (by decide) (by decide +kernel)
  · rw [←readL x hx]; exact b (L 5) 3 (by decide) (by decide +kernel)
  · rw [←readP x hx,show (data x).x=0 from rfl,zero_mul]
    exact z (P 11) (by decide +kernel)
  · rw [←readP x hx]; exact z (P 10) (by decide +kernel)
  · rw [←readP x hx,show (data x).x=0 from rfl,mul_zero,zero_mul]
    exact z (P 9) (by decide +kernel)

#print axioms section_eq
#print axioms v_eq
#print axioms w_eq
#print axioms readL
#print axioms readP
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Tie
