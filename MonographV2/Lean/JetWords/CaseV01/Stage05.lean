import JetWords.Segments
import JetWords.CaseV01.Stage04
namespace JetWords.CaseV01
open ChapterSixVolume
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5500000

private def candidate5 := before m xs sevenCubeOps 1560

/- A single proposed block supplies literal integers for this stage.
Only the slices of its store are used. The kernel checks each equality below. -/
private noncomputable def batch5 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``JetWords.start candidate5 1248 312)

noncomputable def s1272 : State :=
  ⟨1272, ((batch5.store.drop 288).take 24) ++ s1248.store, true⟩

private theorem local1272 : block m xs sevenCubeOps 1248 24 s1248 = s1272 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1272 : before m xs sevenCubeOps 1272 = s1272 :=
  join checked1248 local1272

noncomputable def s1296 : State :=
  ⟨1296, ((batch5.store.drop 264).take 24) ++ s1272.store, true⟩

private theorem local1296 : block m xs sevenCubeOps 1272 24 s1272 = s1296 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1296 : before m xs sevenCubeOps 1296 = s1296 :=
  join checked1272 local1296

noncomputable def s1320 : State :=
  ⟨1320, ((batch5.store.drop 240).take 24) ++ s1296.store, true⟩

private theorem local1320 : block m xs sevenCubeOps 1296 24 s1296 = s1320 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1320 : before m xs sevenCubeOps 1320 = s1320 :=
  join checked1296 local1320

noncomputable def s1344 : State :=
  ⟨1344, ((batch5.store.drop 216).take 24) ++ s1320.store, true⟩

private theorem local1344 : block m xs sevenCubeOps 1320 24 s1320 = s1344 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1344 : before m xs sevenCubeOps 1344 = s1344 :=
  join checked1320 local1344

noncomputable def s1368 : State :=
  ⟨1368, ((batch5.store.drop 192).take 24) ++ s1344.store, true⟩

private theorem local1368 : block m xs sevenCubeOps 1344 24 s1344 = s1368 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1368 : before m xs sevenCubeOps 1368 = s1368 :=
  join checked1344 local1368

noncomputable def s1392 : State :=
  ⟨1392, ((batch5.store.drop 168).take 24) ++ s1368.store, true⟩

private theorem local1392 : block m xs sevenCubeOps 1368 24 s1368 = s1392 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1392 : before m xs sevenCubeOps 1392 = s1392 :=
  join checked1368 local1392

noncomputable def s1416 : State :=
  ⟨1416, ((batch5.store.drop 144).take 24) ++ s1392.store, true⟩

private theorem local1416 : block m xs sevenCubeOps 1392 24 s1392 = s1416 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1416 : before m xs sevenCubeOps 1416 = s1416 :=
  join checked1392 local1416

noncomputable def s1440 : State :=
  ⟨1440, ((batch5.store.drop 120).take 24) ++ s1416.store, true⟩

private theorem local1440 : block m xs sevenCubeOps 1416 24 s1416 = s1440 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1440 : before m xs sevenCubeOps 1440 = s1440 :=
  join checked1416 local1440

noncomputable def s1464 : State :=
  ⟨1464, ((batch5.store.drop 96).take 24) ++ s1440.store, true⟩

private theorem local1464 : block m xs sevenCubeOps 1440 24 s1440 = s1464 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1464 : before m xs sevenCubeOps 1464 = s1464 :=
  join checked1440 local1464

noncomputable def s1488 : State :=
  ⟨1488, ((batch5.store.drop 72).take 24) ++ s1464.store, true⟩

private theorem local1488 : block m xs sevenCubeOps 1464 24 s1464 = s1488 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1488 : before m xs sevenCubeOps 1488 = s1488 :=
  join checked1464 local1488

noncomputable def s1512 : State :=
  ⟨1512, ((batch5.store.drop 48).take 24) ++ s1488.store, true⟩

private theorem local1512 : block m xs sevenCubeOps 1488 24 s1488 = s1512 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1512 : before m xs sevenCubeOps 1512 = s1512 :=
  join checked1488 local1512

noncomputable def s1536 : State :=
  ⟨1536, ((batch5.store.drop 24).take 24) ++ s1512.store, true⟩

private theorem local1536 : block m xs sevenCubeOps 1512 24 s1512 = s1536 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1536 : before m xs sevenCubeOps 1536 = s1536 :=
  join checked1512 local1536

noncomputable def s1560 : State :=
  ⟨1560, ((batch5.store.drop 0).take 24) ++ s1536.store, true⟩

private theorem local1560 : block m xs sevenCubeOps 1536 24 s1536 = s1560 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1560 : before m xs sevenCubeOps 1560 = s1560 :=
  join checked1536 local1560

#print axioms checked1560
end JetWords.CaseV01
