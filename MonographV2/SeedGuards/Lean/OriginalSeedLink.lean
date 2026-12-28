import OriginalSeedGuards
import BothFactors

/-! The guard chart reads the actual one-mark pencil. This includes the
points of the original box that lie outside the contraction box. -/
namespace Ch10Closure.OriginalPencil
open Ch10Closure.OneDirection StructureCompetition.PencilSelection
noncomputable section

set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

theorem readSeed_exact {x : List ℝ} (hx : OriginalBox x) : listSeed (readSeed x) = x := by
  refine List.ext_get (by simp [listSeed,hx.1]) ?_
  intro i hl hr
  rw [← List.getD_eq_get _ 0 ⟨i,hl⟩,← List.getD_eq_get _ 0 ⟨i,hr⟩,
    listSeed_get _ _ (hr.trans_eq hx.1)]
  rfl

theorem printed_factor_data {x : List ℝ} (hx : OriginalBox x) :
    let z := readSeed x
    realF x = seedF z ∧ realG x = seedG z ∧ realTarget x = seedY z := by
  have a := odF_poly (readSeed x)
  have b := odG_poly (readSeed x)
  have c := odTarget_poly (readSeed x)
  rw [readSeed_exact hx] at a b c
  exact ⟨a,b,c⟩

theorem actual_chart {z : SeedVector} (h : Guards z) :
    Realizes (seedPrefix z) (seedA z) (seedG z) (seedChart z) := by
  unfold seedChart
  dsimp only
  apply model_realizes _ rfl
  · have he := upper_reading (seedPrefix z) (seedOperand z 7) (seedOperand z 11)
    rw [seedOperand_eq,seedOperand_eq] at he
    exact he
  exact lower_reading h.1.ne (seedShort z 16) (seedShort z 23) (slot 15 z)

theorem printed_box_pencil (x : List ℝ) (hx : OriginalBox x) :
    let z := readSeed x
    Guards z ∧ Realizes (seedPrefix z) (seedA z) (realG x) (seedChart z) ∧
      selects (seedPrefix z) (realF x) (realG x) ∧ realTarget x = seedY z := by
  have h := Ch10Closure.OriginalPencil.original_box_guards x hx
  obtain ⟨a,b,hab,_⟩ := h.2.2
  have hd : a ≠ b :=
    ne_of_lt (hab.lower.2.trans ((by norm_num : (25:ℝ)/100 < 36/100).trans hab.upper.1))
  obtain ⟨hf,hg,hy⟩ := printed_factor_data hx
  refine ⟨h,?_,?_,hy⟩
  · rw [hg]
    exact actual_chart h
  rw [hf,hg]
  exact projective_selection h.1.ne hab.first.1 hab.second.1 hd h.2.1 (actual_chart h)
    (seedV_mem 31 (readSeed x)) (slot 30 (readSeed x))

#print axioms printed_box_pencil
end
end Ch10Closure.OriginalPencil
