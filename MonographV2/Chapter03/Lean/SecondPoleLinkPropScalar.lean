import SecondPoleLinkPropData

/-! The proportional system is read off the two actual columns and the
mixed row of the four-color map. The independent case is kept separate. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.StagesB OrderedB AffineB
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

open MultiplicationBudget.BReflection.QuarterRank
open Set
set_option maxHeartbeats 3200000
set_option maxRecDepth 25000

variable {E : Type} [Field E] [CharZero E] [Algebra ℚ E]

theorem pair_normalized (w : QuarterRank.Source E) (hy : AlgebraicIndependent ℚ (baseOut w)) (hw : ZeroRows w) (hm' : w 23=1) (hi' : w 15 ≠ 0)
    (hcol : w 13=w 15*head21 w ∧ w 14=w 15*head22 w ∧
      w 16=w 15*w 24 ∧ w 17=w 15*w 25 ∧
      w 18=w 15*head26 w ∧ w 19=w 15*head27 w) :
    False := by
  obtain ⟨hu,hb⟩ := pair_forced w hw hm' hi' hcol
  obtain ⟨h13,h14,h16,h17,h18,h19⟩ := hcol
  refine pair_excluded _ _ _ _ _ _ _ _ _ _ (pair_support w hy hw hm' hu hb) ?_ ?_ ?_
  · have h := oneResidual3_zero w hw hm'
    unfold oneResidual3 at h
    rw [h13,h14,h16,h17] at h
    unfold head21 head22 at h
    rw [hm',hu] at h
    unfold pairU at h
    apply mul_left_cancel₀ hi'
    unfold pairL pairI
    linear_combination 2*h
  · have h : hRow w 1=0 := hw.2 (1:Fin 7)
    rw [hRow,head_eq21 w hw,head_eq22 w hw,head_eq26 w hw,head_eq27 w hw,
      head_eq29 w hw,head_eq30 w hw,h18,h19] at h
    unfold head29 head30 at h
    rw [h13,h14,h16,h17] at h
    unfold head21 head22 head26 head27 at h
    rw [hm',oneSol6_eq w hw hm',oneSol8_eq w hw hm'] at h
    unfold oneSol6 oneSol8 at h
    rw [hu,hb] at h
    unfold pairU pairB at h
    apply mul_left_cancel₀ hi'
    unfold pairZ pairJ
    linear_combination 8*h
  have h : hRow w 0=0 := hw.2 (0:Fin 7)
  rw [hRow,head_eq22 w hw,head_eq26 w hw,head_eq27 w hw,
    head_eq29 w hw,head_eq30 w hw,h18,h19] at h
  unfold head29 head30 at h
  rw [h13,h14,h16,h17] at h
  unfold head21 head22 head26 head27 at h
  rw [hm',oneSol6_eq w hw hm',oneSol8_eq w hw hm',oneSol10_eq w hw hm'] at h
  unfold oneSol6 oneSol8 oneSol10 at h
  rw [hu,hb] at h
  unfold pairU pairB at h
  apply mul_left_cancel₀ hi'
  unfold pairV pairH
  linear_combination 8*h

#print axioms pair_normalized
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
