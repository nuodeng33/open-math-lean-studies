import JetWords.Slim.Core
import JetWords.Slim.V04.Checked02

namespace JetWords.Slim.V04.Checked
set_option maxRecDepth 72000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5500000

private def trial960 := before m xs sevenCubeOps 960
private noncomputable def tab960 : List Packed := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeLive ``JetWords.Slim.V04.m m trial960 320 [646,652,662,664,666,668,670,671,676,682,692,694,696,698,700,702,703,706,722,727,728,729,731,733,735,739,749,751,760,761,762,763,764,765,766,767,777,779,787,788,789,793,795,797,799,808,810,818,820,821,825,827,829,831,842,844,853,855,857,859,861,863,868,870,872,874,876,878,880,882,884,886,888,890,892,894,895,896,903,904,905,906,907,908,910,912,914,916,918,920,922,924,926,927,930,934,936,938,940,942,944,945,946,947,948,949,950,951,952,953,954,955,956,957,958,959])
private noncomputable def ref960 : State := ⟨960, tab960, true⟩

noncomputable def raw672 := block m xs sevenCubeOps 640 32 s640
noncomputable def s672 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s640 ``raw672 ``ref960 672 32 [646,652,662,664,666,668,670,671])

private theorem part672 : block m xs sevenCubeOps 640 32 s640 = s672 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked672 : before m xs sevenCubeOps 672 = s672 :=
  join checked640 part672

noncomputable def raw704 := block m xs sevenCubeOps 672 32 s672
noncomputable def s704 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s672 ``raw704 ``ref960 704 32 [676,682,692,694,696,698,700,702,703])

private theorem part704 : block m xs sevenCubeOps 672 32 s672 = s704 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked704 : before m xs sevenCubeOps 704 = s704 :=
  join checked672 part704

noncomputable def raw736 := block m xs sevenCubeOps 704 32 s704
noncomputable def s736 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s704 ``raw736 ``ref960 736 32 [706,722,727,728,729,731,733,735])

private theorem part736 : block m xs sevenCubeOps 704 32 s704 = s736 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked736 : before m xs sevenCubeOps 736 = s736 :=
  join checked704 part736

noncomputable def raw768 := block m xs sevenCubeOps 736 32 s736
noncomputable def s768 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s736 ``raw768 ``ref960 768 32 [739,749,751,760,761,762,763,764,765,766,767])

private theorem part768 : block m xs sevenCubeOps 736 32 s736 = s768 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked768 : before m xs sevenCubeOps 768 = s768 :=
  join checked736 part768

noncomputable def raw800 := block m xs sevenCubeOps 768 32 s768
noncomputable def s800 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s768 ``raw800 ``ref960 800 32 [777,779,787,788,789,793,795,797,799])

private theorem part800 : block m xs sevenCubeOps 768 32 s768 = s800 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked800 : before m xs sevenCubeOps 800 = s800 :=
  join checked768 part800

noncomputable def raw832 := block m xs sevenCubeOps 800 32 s800
noncomputable def s832 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s800 ``raw832 ``ref960 832 32 [808,810,818,820,821,825,827,829,831])

private theorem part832 : block m xs sevenCubeOps 800 32 s800 = s832 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked832 : before m xs sevenCubeOps 832 = s832 :=
  join checked800 part832

noncomputable def raw864 := block m xs sevenCubeOps 832 32 s832
noncomputable def s864 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s832 ``raw864 ``ref960 864 32 [842,844,853,855,857,859,861,863])

private theorem part864 : block m xs sevenCubeOps 832 32 s832 = s864 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked864 : before m xs sevenCubeOps 864 = s864 :=
  join checked832 part864

noncomputable def raw896 := block m xs sevenCubeOps 864 32 s864
noncomputable def s896 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s864 ``raw896 ``ref960 896 32 [868,870,872,874,876,878,880,882,884,886,888,890,892,894,895])

private theorem part896 : block m xs sevenCubeOps 864 32 s864 = s896 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked896 : before m xs sevenCubeOps 896 = s896 :=
  join checked864 part896

noncomputable def raw928 := block m xs sevenCubeOps 896 32 s896
noncomputable def s928 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s896 ``raw928 ``ref960 928 32 [896,903,904,905,906,907,908,910,912,914,916,918,920,922,924,926,927])

private theorem part928 : block m xs sevenCubeOps 896 32 s896 = s928 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked928 : before m xs sevenCubeOps 928 = s928 :=
  join checked896 part928

noncomputable def raw960 := block m xs sevenCubeOps 928 32 s928
noncomputable def s960 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s928 ``raw960 ``ref960 960 32 [930,934,936,938,940,942,944,945,946,947,948,949,950,951,952,953,954,955,956,957,958,959])

private theorem part960 : block m xs sevenCubeOps 928 32 s928 = s960 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked960 : before m xs sevenCubeOps 960 = s960 :=
  join checked928 part960

#print axioms checked960
end JetWords.Slim.V04.Checked
