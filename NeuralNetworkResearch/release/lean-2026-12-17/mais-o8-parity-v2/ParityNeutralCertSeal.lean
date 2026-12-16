import ParityNeutralCertConsume
import ParityHeaderSeal

noncomputable section
namespace MAIS.CoinLine.Parity.SingleTail.Neutral
open Mixed
open MAIS.CoinLine.Parity.Original
attribute [local irreducible] live
set_option maxRecDepth 4096

theorem table_complete : CompleteNeutralTable := by
  intro s p c n h
  exact candidate_certificate h

theorem visible_no_equal_switch_norms {η : ℝ} {S : State} {U : Hidden} {t : Site}
    (hv : VisibleEnd η S U) (hE : energy (unpack S)≤47/η)
    (ht : g U t=0) (huniq : ∀ j, j≠t → g U j≠0) :
    size (gradient0 (live L U))≠size (gradient0 (insert t (live L U))) :=
  visible_no_equal_norm_from_checked_table table_complete hv hE ht huniq

theorem visible_no_double_neutral {η : ℝ} {S : State} {U : Hidden} {t : Site}
    (he : 0<η) (hv : VisibleEnd η S U) (hE : energy (unpack S)≤47/η)
    (ht : g U t=0) (huniq : ∀ j, j≠t → g U j≠0) :
    ¬(exponent η U (live L U)=0 ∧ exponent η U (insert t (live L U))=0) := by
  rintro ⟨hF,hG⟩
  have hn : η^2*size (gradient0 (live L U))=η^2*size (gradient0 (insert t (live L U))) := by
    unfold exponent at hF hG
    linarith only [hF,hG]
  exact visible_no_equal_switch_norms hv hE ht huniq
    (mul_left_cancel₀ (pow_ne_zero 2 he.ne') hn)

theorem visible_no_active_zero {η : ℝ} {S : State} {U : Hidden} {t : Site}
    (hv : VisibleEnd η S U) (hE : energy (unpack S)≤47/η)
    (ht : g U t=0) (huniq : ∀ j, j≠t → g U j≠0) :
    normal (insert t (live L U)) t≠0 :=
  visible_no_active_zero_from_checked_table table_complete hv hE ht huniq

#print axioms table_complete
#print axioms visible_no_double_neutral
#print axioms visible_no_active_zero
end MAIS.CoinLine.Parity.SingleTail.Neutral
