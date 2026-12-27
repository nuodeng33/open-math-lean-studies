import SecondPoleLinkProp

/-! A plane containing the constant direction cannot occur. The two pure
columns determine the readout constants before using the fourth mixed row. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.StagesB OrderedB AffineB
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

open MultiplicationBudget.BReflection.QuarterRank
open Set
set_option maxHeartbeats 5000000
set_option maxRecDepth 22000

variable {E : Type} [Field E] [CharZero E] [Algebra ℚ E]

def verticalT (w : QuarterRank.Source E) :=
  -(w 1)^2*w 24+(w 1)^2*w 4-w 1*w 0+w 1*w 24*w 4-w 1*(w 4)^2+
    w 1*w 7/2+w 0*w 24-w 24*w 3-w 24*w 7/2+w 4*w 3

omit [Algebra ℚ E] in
theorem vertical_readout (w v : QuarterRank.Source E) (hw : ZeroRows w) (hv : ZeroRows v)
    (hm : w 23=1) (hi : v 23=1) (hb : ∀ j : Fin 31, j.val < 13 → v j = w j)
    (hn : v 24=w 24) (hf : w 25 ≠ v 25) :
    w 5=0 ∧ w 2=verticalT w ∧ w 6=threeSol6 w ∧ w 9=threeSol9 w ∧
      w 8=(w 2+(w 1-w 4)*w 0)*w 7 ∧ w 10=0 := by
  have h6 := oneSol6_eq v hv hi
  have h8 := oneSol8_eq v hv hi
  have h10 := oneSol10_eq v hv hi
  simp (disch := decide) only [oneSol6,hb,hn] at h6
  simp (disch := decide) only [oneSol8,hb,hn] at h8
  simp (disch := decide) only [oneSol10,hb,hn] at h10
  have h6' := oneSol6_eq w hw hm
  have h8' := oneSol8_eq w hw hm
  have h10' := oneSol10_eq w hw hm
  unfold oneSol6 at h6'
  unfold oneSol8 at h8'
  unfold oneSol10 at h10'
  have ht := sub_ne_zero.mpr hf
  have ha : w 5=0 := by
    apply mul_left_cancel₀ ht
    linear_combination h6 - h6'
  simp [ha] at h6' h8 h8' h10 h10'
  have hT : w 2=verticalT w := by
    apply mul_left_cancel₀ ht
    unfold verticalT
    linear_combination (h8-h8')/2
  have hV : w 6=threeSol6 w := by
    unfold threeSol6
    rw [hT] at h6'
    unfold verticalT at h6'
    linear_combination h6'
  have hB : w 9=threeSol9 w := by
    apply mul_left_cancel₀ ht
    unfold threeSol9
    rw [hT] at h10 h10'
    unfold verticalT at h10 h10'
    linear_combination 2*(h10-h10')
  rw [hT,hB] at h8' h10'
  unfold verticalT threeSol9 at h8' h10'
  refine ⟨ha,hT,hV,hB,?_,?_⟩
  · rw [hT]
    unfold verticalT
    linear_combination h8'
  linear_combination h10'

#print axioms verticalT
#print axioms vertical_readout
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
