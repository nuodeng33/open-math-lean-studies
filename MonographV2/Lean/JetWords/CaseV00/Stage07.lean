import JetWords.Segments
import JetWords.CaseV00.Stage06
namespace JetWords.CaseV00
open ChapterSixVolume
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5500000

private def candidate7 := before m xs sevenConeOps 1344

/- A single proposed block supplies literal integers for this stage.
Only the slices of its store are used. The kernel checks each equality below. -/
private noncomputable def batch7 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``JetWords.start candidate7 1152 192)

noncomputable def s1176 : State :=
  ⟨1176, ((batch7.store.drop 168).take 24) ++ s1152.store, true⟩

private theorem local1176 : block m xs sevenConeOps 1152 24 s1152 = s1176 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1176 : before m xs sevenConeOps 1176 = s1176 :=
  join checked1152 local1176

noncomputable def s1200 : State :=
  ⟨1200, ((batch7.store.drop 144).take 24) ++ s1176.store, true⟩

private theorem local1200 : block m xs sevenConeOps 1176 24 s1176 = s1200 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1200 : before m xs sevenConeOps 1200 = s1200 :=
  join checked1176 local1200

noncomputable def s1224 : State :=
  ⟨1224, ((batch7.store.drop 120).take 24) ++ s1200.store, true⟩

private theorem local1224 : block m xs sevenConeOps 1200 24 s1200 = s1224 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1224 : before m xs sevenConeOps 1224 = s1224 :=
  join checked1200 local1224

noncomputable def s1248 : State :=
  ⟨1248, ((batch7.store.drop 96).take 24) ++ s1224.store, true⟩

private theorem local1248 : block m xs sevenConeOps 1224 24 s1224 = s1248 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1248 : before m xs sevenConeOps 1248 = s1248 :=
  join checked1224 local1248

noncomputable def s1272 : State :=
  ⟨1272, ((batch7.store.drop 72).take 24) ++ s1248.store, true⟩

private theorem local1272 : block m xs sevenConeOps 1248 24 s1248 = s1272 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1272 : before m xs sevenConeOps 1272 = s1272 :=
  join checked1248 local1272

noncomputable def s1296 : State :=
  ⟨1296, ((batch7.store.drop 48).take 24) ++ s1272.store, true⟩

private theorem local1296 : block m xs sevenConeOps 1272 24 s1272 = s1296 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1296 : before m xs sevenConeOps 1296 = s1296 :=
  join checked1272 local1296

noncomputable def s1320 : State :=
  ⟨1320, ((batch7.store.drop 24).take 24) ++ s1296.store, true⟩

private theorem local1320 : block m xs sevenConeOps 1296 24 s1296 = s1320 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1320 : before m xs sevenConeOps 1320 = s1320 :=
  join checked1296 local1320

noncomputable def s1344 : State :=
  ⟨1344, ((batch7.store.drop 0).take 24) ++ s1320.store, true⟩

private theorem local1344 : block m xs sevenConeOps 1320 24 s1320 = s1344 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1344 : before m xs sevenConeOps 1344 = s1344 :=
  join checked1320 local1344

#print axioms checked1344
end JetWords.CaseV00
