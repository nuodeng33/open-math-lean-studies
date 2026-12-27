import SecondFiniteOriginalSwap
import SecondFiniteOneLostRankConsumer

namespace MultiplicationBudget.BReflection.Semilinear
open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.QuarterRank
noncomputable section
variable {E:Type} [Field E] [Algebra ℚ E]
set_option maxHeartbeats 1500000
set_option maxRecDepth 24000

omit [Algebra ℚ E] in
theorem secondFiniteSwap_mask_agree (A B:Bool) (z:ℕ→E) (j:ℕ) (hj:j<41):
    secondChartMask B A (secondFiniteSwap z) j=secondFiniteSwap (secondChartMask A B z) j:=by
  have cut : ∀ a b : Bool, ∀ i : Fin 41,
      secondChartCut b a i.val=secondChartCut a b (secondFiniteSwapIndex i.val).val := by
    decide +kernel
  change (if secondChartCut B A j then 0 else z (secondFiniteSwapIndex j).val) =
    (if secondChartCut A B (secondFiniteSwapIndex j).val then 0 else z (secondFiniteSwapIndex j).val)
  rw [show secondChartCut B A j = _ from cut A B ⟨j,hj⟩]

theorem secondFiniteSwap_mask_row0 (A B:Bool) (z:ℕ→E):
    evalR 41 (secondChartMask B A (secondFiniteSwap z)) biProjectedRow0=
      evalR 41 (secondChartMask A B z) biProjectedRow0:=by
  have h:=secondRow_support_eval_agree (Finset.range 41) (secondChartMask B A (secondFiniteSwap z))
    (secondFiniteSwap (secondChartMask A B z)) (fun j hj=>secondFiniteSwap_mask_agree A B z j (Finset.mem_range.mp hj)) 41 biProjectedRow0 (by decide +kernel)
  exact h.trans (secondFiniteSwap_row0 (secondChartMask A B z))
theorem secondFiniteSwap_mask_row1 (A B:Bool) (z:ℕ→E):
    evalR 41 (secondChartMask B A (secondFiniteSwap z)) biProjectedRow1=
      evalR 41 (secondChartMask A B z) biProjectedRow1:=by
  have h:=secondRow_support_eval_agree (Finset.range 41) (secondChartMask B A (secondFiniteSwap z))
    (secondFiniteSwap (secondChartMask A B z)) (fun j hj=>secondFiniteSwap_mask_agree A B z j (Finset.mem_range.mp hj)) 41 biProjectedRow1 (by decide +kernel)
  exact h.trans (secondFiniteSwap_row1 (secondChartMask A B z))
theorem secondFiniteSwap_mask_row2 (A B:Bool) (z:ℕ→E):
    evalR 41 (secondChartMask B A (secondFiniteSwap z)) biProjectedRow2=
      evalR 41 (secondChartMask A B z) biProjectedRow2:=by
  have h:=secondRow_support_eval_agree (Finset.range 41) (secondChartMask B A (secondFiniteSwap z))
    (secondFiniteSwap (secondChartMask A B z)) (fun j hj=>secondFiniteSwap_mask_agree A B z j (Finset.mem_range.mp hj)) 41 biProjectedRow2 (by decide +kernel)
  exact h.trans (secondFiniteSwap_row2 (secondChartMask A B z))
theorem secondFiniteSwap_mask_row3 (A B:Bool) (z:ℕ→E):
    evalR 41 (secondChartMask B A (secondFiniteSwap z)) biProjectedRow3=
      evalR 41 (secondChartMask A B z) biProjectedRow3:=by
  have h:=secondRow_support_eval_agree (Finset.range 41) (secondChartMask B A (secondFiniteSwap z))
    (secondFiniteSwap (secondChartMask A B z)) (fun j hj=>secondFiniteSwap_mask_agree A B z j (Finset.mem_range.mp hj)) 41 biProjectedRow3 (by decide +kernel)
  exact h.trans (secondFiniteSwap_row3 (secondChartMask A B z))
theorem secondFiniteSwap_mask_row4 (A B:Bool) (z:ℕ→E):
    evalR 41 (secondChartMask B A (secondFiniteSwap z)) biProjectedRow4=
      evalR 41 (secondChartMask A B z) biProjectedRow5:=by
  have h:=secondRow_support_eval_agree (Finset.range 41) (secondChartMask B A (secondFiniteSwap z))
    (secondFiniteSwap (secondChartMask A B z)) (fun j hj=>secondFiniteSwap_mask_agree A B z j (Finset.mem_range.mp hj)) 41 biProjectedRow4 (by decide +kernel)
  exact h.trans (secondFiniteSwap_row4 (secondChartMask A B z))
theorem secondFiniteSwap_mask_row5 (A B:Bool) (z:ℕ→E):
    evalR 41 (secondChartMask B A (secondFiniteSwap z)) biProjectedRow5=
      evalR 41 (secondChartMask A B z) biProjectedRow4:=by
  have h:=secondRow_support_eval_agree (Finset.range 41) (secondChartMask B A (secondFiniteSwap z))
    (secondFiniteSwap (secondChartMask A B z)) (fun j hj=>secondFiniteSwap_mask_agree A B z j (Finset.mem_range.mp hj)) 41 biProjectedRow5 (by decide +kernel)
  exact h.trans (secondFiniteSwap_row5 (secondChartMask A B z))
theorem secondFiniteSwap_mask_row6 (A B:Bool) (z:ℕ→E):
    evalR 41 (secondChartMask B A (secondFiniteSwap z)) biProjectedRow6=
      evalR 41 (secondChartMask A B z) biProjectedRow6:=by
  have h:=secondRow_support_eval_agree (Finset.range 41) (secondChartMask B A (secondFiniteSwap z))
    (secondFiniteSwap (secondChartMask A B z)) (fun j hj=>secondFiniteSwap_mask_agree A B z j (Finset.mem_range.mp hj)) 41 biProjectedRow6 (by decide +kernel)
  exact h.trans (secondFiniteSwap_row6 (secondChartMask A B z))
theorem secondFiniteSwap_mask_row7 (A B:Bool) (z:ℕ→E):
    evalR 41 (secondChartMask B A (secondFiniteSwap z)) biProjectedRow7=
      evalR 41 (secondChartMask A B z) biProjectedRow8:=by
  have h:=secondRow_support_eval_agree (Finset.range 41) (secondChartMask B A (secondFiniteSwap z))
    (secondFiniteSwap (secondChartMask A B z)) (fun j hj=>secondFiniteSwap_mask_agree A B z j (Finset.mem_range.mp hj)) 41 biProjectedRow7 (by decide +kernel)
  exact h.trans (secondFiniteSwap_row7 (secondChartMask A B z))
theorem secondFiniteSwap_mask_row8 (A B:Bool) (z:ℕ→E):
    evalR 41 (secondChartMask B A (secondFiniteSwap z)) biProjectedRow8=
      evalR 41 (secondChartMask A B z) biProjectedRow7:=by
  have h:=secondRow_support_eval_agree (Finset.range 41) (secondChartMask B A (secondFiniteSwap z))
    (secondFiniteSwap (secondChartMask A B z)) (fun j hj=>secondFiniteSwap_mask_agree A B z j (Finset.mem_range.mp hj)) 41 biProjectedRow8 (by decide +kernel)
  exact h.trans (secondFiniteSwap_row8 (secondChartMask A B z))
theorem secondFiniteSwap_mask_row9 (A B:Bool) (z:ℕ→E):
    evalR 41 (secondChartMask B A (secondFiniteSwap z)) biProjectedRow9=
      evalR 41 (secondChartMask A B z) biProjectedRow9:=by
  have h:=secondRow_support_eval_agree (Finset.range 41) (secondChartMask B A (secondFiniteSwap z))
    (secondFiniteSwap (secondChartMask A B z)) (fun j hj=>secondFiniteSwap_mask_agree A B z j (Finset.mem_range.mp hj)) 41 biProjectedRow9 (by decide +kernel)
  exact h.trans (secondFiniteSwap_row9 (secondChartMask A B z))

theorem secondFinitePolarRows_swap (A B:Bool) (z:ℕ→E)
    (h:secondFinitePolarRows A B z):secondFinitePolarRows B A (secondFiniteSwap z):=by
  unfold secondFinitePolarRows at h ⊢
  rw [secondFiniteSwap_mask_row0,secondFiniteSwap_mask_row1,secondFiniteSwap_mask_row2]
  change (z 1=0 ∧ z 0=0 ∧ _ ∧ z 20=_) ∨
    (z 3=8*z 1*z 6 ∧ z 2=8*z 0*z 6 ∧ _ ∧ z 20=_ ∧ _ ) ∨
    (z 3=0 ∧ z 2=0 ∧ z 20=_ ∧ _ ∧ _) 
  rcases h with ⟨ha,hb,hH,he⟩|⟨hf,hg,hH,he,hm⟩|⟨hf,hg,he,h1,h0⟩
  · exact Or.inl ⟨hb,ha,hH,he⟩
  · refine Or.inr (Or.inl ⟨hg,hf,hH,he,?_⟩)
    change -2*evalR 41 (secondChartMask A B z) biProjectedRow1 +
      3*(z 1*z 2+z 0*z 3)+80*z 1*z 0*z 6=0
    linear_combination hm
  · exact Or.inr (Or.inr ⟨hg,hf,he,h1,h0⟩)

theorem secondFinite_other_lost_rank_excluded (z:ℕ→E)
    (hAI:AlgebraicIndependent ℚ (biScalarLabels z))
    (hp:secondFiniteLostPriority (secondFiniteSwap z)) (hpolar:secondFinitePolarRows true false z)
    (h3:evalR 41 (secondChartMask true false z) biProjectedRow3=0)
    (h4:evalR 41 (secondChartMask true false z) biProjectedRow4=0)
    (h5:evalR 41 (secondChartMask true false z) biProjectedRow5=0)
    (h6:evalR 41 (secondChartMask true false z) biProjectedRow6=0)
    (h7:evalR 41 (secondChartMask true false z) biProjectedRow7=0)
    (h8:evalR 41 (secondChartMask true false z) biProjectedRow8=0)
    (h9:evalR 41 (secondChartMask true false z) biProjectedRow9=0):False:=by
  exact secondFinite_one_lost_rank_excluded (secondFiniteSwap z) (secondFiniteSwap_independent z hAI)
    hp (secondFinitePolarRows_swap true false z hpolar)
    ((secondFiniteSwap_mask_row3 true false z).trans h3)
    ((secondFiniteSwap_mask_row4 true false z).trans h5)
    ((secondFiniteSwap_mask_row5 true false z).trans h4)
    ((secondFiniteSwap_mask_row6 true false z).trans h6)
    ((secondFiniteSwap_mask_row7 true false z).trans h8)
    ((secondFiniteSwap_mask_row8 true false z).trans h7)
    ((secondFiniteSwap_mask_row9 true false z).trans h9)

#print axioms secondFinitePolarRows_swap
#print axioms secondFinite_other_lost_rank_excluded
end
end MultiplicationBudget.BReflection.Semilinear
