import SevenOriginalAnchorJointFailure
open MeasureTheory Set
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 150000
attribute [local irreducible] originalPrefixBad37 originalPrefixBadPair actualFinPrefixGood

theorem originalPrefixGood_of_notBad37 (n k:ℕ) (γ Δ:ℝ) (z:Fin 37→ℝ)
    (hh:z∉originalPrefixBad37 n k γ Δ) :
    (fun i:Fin 36=>z i.succ)∈actualFinPrefixGood n k (z 0/22) γ Δ := by
  have he : Fin.removeNth (0:Fin 37) z = (fun i:Fin 36=>z i.succ) := by
    funext i
    simp only [Fin.removeNth_apply,Fin.zero_succAbove]
  unfold originalPrefixBad37 originalPrefixBadPair at hh
  simpa only [Set.mem_preimage,Set.mem_ofPred_eq,MeasurableEquiv.piFinSuccAbove_apply,
    Fin.insertNthEquiv_symm_apply,he,not_not] using hh

#print axioms originalPrefixGood_of_notBad37
end
end ChapterSixVolume
