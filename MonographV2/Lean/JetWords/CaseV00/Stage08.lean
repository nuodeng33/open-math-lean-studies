import JetWords.Segments
import JetWords.CaseV00.Stage07
namespace JetWords.CaseV00
open ChapterSixVolume
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5500000

private def candidate8 := before m xs sevenConeOps 1536

/- A single proposed block supplies literal integers for this stage.
Only the slices of its store are used. The kernel checks each equality below. -/
private noncomputable def batch8 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``JetWords.start candidate8 1344 192)

noncomputable def s1368 : State :=
  ⟨1368, ((batch8.store.drop 168).take 24) ++ s1344.store, true⟩

private theorem local1368 : block m xs sevenConeOps 1344 24 s1344 = s1368 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1368 : before m xs sevenConeOps 1368 = s1368 :=
  join checked1344 local1368

noncomputable def s1392 : State :=
  ⟨1392, ((batch8.store.drop 144).take 24) ++ s1368.store, true⟩

private theorem local1392 : block m xs sevenConeOps 1368 24 s1368 = s1392 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1392 : before m xs sevenConeOps 1392 = s1392 :=
  join checked1368 local1392

noncomputable def s1416 : State :=
  ⟨1416, ((batch8.store.drop 120).take 24) ++ s1392.store, true⟩

private theorem local1416 : block m xs sevenConeOps 1392 24 s1392 = s1416 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1416 : before m xs sevenConeOps 1416 = s1416 :=
  join checked1392 local1416

noncomputable def s1440 : State :=
  ⟨1440, ((batch8.store.drop 96).take 24) ++ s1416.store, true⟩

private theorem local1440 : block m xs sevenConeOps 1416 24 s1416 = s1440 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1440 : before m xs sevenConeOps 1440 = s1440 :=
  join checked1416 local1440

noncomputable def s1464 : State :=
  ⟨1464, ((batch8.store.drop 72).take 24) ++ s1440.store, true⟩

private theorem local1464 : block m xs sevenConeOps 1440 24 s1440 = s1464 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1464 : before m xs sevenConeOps 1464 = s1464 :=
  join checked1440 local1464

noncomputable def s1488 : State :=
  ⟨1488, ((batch8.store.drop 48).take 24) ++ s1464.store, true⟩

private theorem local1488 : block m xs sevenConeOps 1464 24 s1464 = s1488 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1488 : before m xs sevenConeOps 1488 = s1488 :=
  join checked1464 local1488

noncomputable def s1512 : State :=
  ⟨1512, ((batch8.store.drop 24).take 24) ++ s1488.store, true⟩

private theorem local1512 : block m xs sevenConeOps 1488 24 s1488 = s1512 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1512 : before m xs sevenConeOps 1512 = s1512 :=
  join checked1488 local1512

noncomputable def s1536 : State :=
  ⟨1536, ((batch8.store.drop 0).take 24) ++ s1512.store, true⟩

private theorem local1536 : block m xs sevenConeOps 1512 24 s1512 = s1536 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1536 : before m xs sevenConeOps 1536 = s1536 :=
  join checked1512 local1536

#print axioms checked1536
end JetWords.CaseV00
