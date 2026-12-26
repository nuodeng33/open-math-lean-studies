import SixRawStageF0
import SixRawStageF1
import SixRawStageF2
import SixRawStageF3
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
theorem raw_F_step_all (p:Fin 20):rawTauFStep rawLit_Fstages[p.val]! p.val=rawLit_Fstages[p.val+1]!:=by
  fin_cases p
  · exact raw_F_step_0
  · exact raw_F_step_1
  · exact raw_F_step_2
  · exact raw_F_step_3
  · exact raw_F_step_4
  · exact raw_F_step_5
  · exact raw_F_step_6
  · exact raw_F_step_7
  · exact raw_F_step_8
  · exact raw_F_step_9
  · exact raw_F_step_10
  · exact raw_F_step_11
  · exact raw_F_step_12
  · exact raw_F_step_13
  · exact raw_F_step_14
  · exact raw_F_step_15
  · exact raw_F_step_16
  · exact raw_F_step_17
  · exact raw_F_step_18
  · exact raw_F_step_19

theorem raw_F_fold (n:ℕ) (hn:n≤20):
    (List.range n).foldl rawTauFStep (Array.replicate 21 0)=rawLit_Fstages[n]!:=by
  induction n with
  | zero=>exact raw_F_init
  | succ n ih=>
    rw [List.range_succ,List.foldl_append,ih (by omega)]
    exact raw_F_step_all ⟨n,by omega⟩


end
end ChapterSixVolume
