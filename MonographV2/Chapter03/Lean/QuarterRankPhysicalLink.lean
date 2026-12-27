import QuarterRankModel
import StagesB.Short
namespace MultiplicationBudget.BReflection.QuarterRank
open Polynomial
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
variable {R:Type} [CommRing R]

/-- The literal actual rank rows expressed in the original nilpotent algebra. -/
def toDual (x:Quad R) : MultiplicationBudget.StagesB.D₂ R :=
  MultiplicationBudget.StagesB.quad x.a x.b x.c x.d

lemma toDual_add (x y:Quad R) : toDual (MF25.BQuarterTwist.Quad.add x y)=toDual x+toDual y := rfl
lemma toDual_mul (x y:Quad R) : toDual (MF25.BQuarterTwist.Quad.originalMul x y)=toDual x*toDual y := by
  apply MultiplicationBudget.StagesB.quad_ext <;> simp [toDual,MF25.BQuarterTwist.Quad.originalMul]
  ring

lemma exact_short_link (x:Source R) : toDual (out x)=MultiplicationBudget.StagesB.short x := by
  have hc : toDual (oct x)=MultiplicationBudget.StagesB.oct4 x := rfl
  have hsev : seventh x=MultiplicationBudget.AffineB.seventh x := by
    unfold seventh MultiplicationBudget.AffineB.seventh
    ring
  have hd : toDual (twelve x)=MultiplicationBudget.StagesB.twelve4 x := by
    unfold twelve MultiplicationBudget.StagesB.twelve4 toDual
    rw [hsev]
  have hu : toDual (upoly x)=MultiplicationBudget.StagesB.u4 x := rfl
  have hv : toDual (vpoly x)=MultiplicationBudget.StagesB.v4 x := rfl
  have hr : toDual (rpoly x)=MultiplicationBudget.StagesB.r4 x := rfl
  have hs (a:R) : toDual (scalar a)=MultiplicationBudget.StagesB.scalar a := rfl
  simp only [out,MultiplicationBudget.StagesB.short,toDual_add,toDual_mul,hc,hd,hu,hv,hr,hs]

lemma core_column_original (x:Source R) (j:Fin 31) :
    MultiplicationBudget.StagesB.H x j=
      (MultiplicationBudget.StagesB.atIndex (j.val%4) (toDual (out x))).coeff (j.val/4) := by
  rw [exact_short_link,MultiplicationBudget.StagesB.compressed]

lemma fixedOut_original (x:Source R) : fixedOut x=fun i=>MultiplicationBudget.StagesB.H x (fixedIndex i) := by
  funext i
  rw [core_column_original]
  fin_cases i <;> rfl

lemma oddOut_original (x:Source R) : oddOut x=fun i=>MultiplicationBudget.StagesB.H x (oddIndex i) := by
  funext i
  rw [core_column_original]
  fin_cases i <;> rfl

#print axioms exact_short_link
#print axioms fixedOut_original
#print axioms oddOut_original
end
end MultiplicationBudget.BReflection.QuarterRank
