import KSFullPointMissWitness

namespace KSPointMiss
open CategoryTheory KSEraseSources KSProductEnd
open scoped Matrix Manifold ContDiff
noncomputable section

open KSOctet (space)
open KSVisibleProduct (subset)
open KSPointPlan (source count)
open KSJointCuts (stalk)
open KSReceipt (Tables)
open KSTag (actual Selection)
open KSFragment (cell)
open KSPointUpper (agrees Arrow)
open scoped KSTag Classical KSOctet KSRealStalk KSSlit KSJointCuts
variable {J : Type} [Fintype J] (probe : J → space) (D : Tables)

theorem weight : KSTag.sum (witness probe) = ((missed probe).card:ℚ)/16 := by
  unfold KSTag.sum
  rw [Finset.sum_eq_single_of_mem 6 (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem 7 (Finset.mem_univ _)]
    · have v : NineTable.tangentSum 6 7=1048576 := by rw [NineTable.readings];decide +kernel
      have c : Nat.card (actual (6,7))=16777216 :=
        (Nat.card_eq_fintype_card.trans KSPointPlan.sourceSize)
      rw [v,c]
      have t := tally probe
      unfold source at t
      rw [t]
      norm_num
      ring
    intro j _ e
    exact otherWeight probe _ _ (fun t => e (congrArg Prod.snd t))
  intro i _ e
  exact Finset.sum_eq_zero fun j _ => otherWeight probe i j (fun t => e (congrArg Prod.fst t))

theorem margin :
    ((count - Fintype.card J:ℕ) : ℚ) /16 ≤ KSTag.sum (witness probe) := by
  rw [weight]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (unseen probe)) (by norm_num)

end
end KSPointMiss