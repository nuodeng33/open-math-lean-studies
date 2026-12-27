import JetWords.Segments
import JetWords.CaseV01.Stage03
namespace JetWords.CaseV01
open ChapterSixVolume
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5500000

private def candidate4 := before m xs sevenCubeOps 1248

/- A single proposed block supplies literal integers for this stage.
Only the slices of its store are used. The kernel checks each equality below. -/
private noncomputable def batch4 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``JetWords.start candidate4 936 312)

noncomputable def s960 : State :=
  ⟨960, ((batch4.store.drop 288).take 24) ++ s936.store, true⟩

private theorem local960 : block m xs sevenCubeOps 936 24 s936 = s960 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked960 : before m xs sevenCubeOps 960 = s960 :=
  join checked936 local960

noncomputable def s984 : State :=
  ⟨984, ((batch4.store.drop 264).take 24) ++ s960.store, true⟩

private theorem local984 : block m xs sevenCubeOps 960 24 s960 = s984 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked984 : before m xs sevenCubeOps 984 = s984 :=
  join checked960 local984

noncomputable def s1008 : State :=
  ⟨1008, ((batch4.store.drop 240).take 24) ++ s984.store, true⟩

private theorem local1008 : block m xs sevenCubeOps 984 24 s984 = s1008 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1008 : before m xs sevenCubeOps 1008 = s1008 :=
  join checked984 local1008

noncomputable def s1032 : State :=
  ⟨1032, ((batch4.store.drop 216).take 24) ++ s1008.store, true⟩

private theorem local1032 : block m xs sevenCubeOps 1008 24 s1008 = s1032 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1032 : before m xs sevenCubeOps 1032 = s1032 :=
  join checked1008 local1032

noncomputable def s1056 : State :=
  ⟨1056, ((batch4.store.drop 192).take 24) ++ s1032.store, true⟩

private theorem local1056 : block m xs sevenCubeOps 1032 24 s1032 = s1056 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1056 : before m xs sevenCubeOps 1056 = s1056 :=
  join checked1032 local1056

noncomputable def s1080 : State :=
  ⟨1080, ((batch4.store.drop 168).take 24) ++ s1056.store, true⟩

private theorem local1080 : block m xs sevenCubeOps 1056 24 s1056 = s1080 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1080 : before m xs sevenCubeOps 1080 = s1080 :=
  join checked1056 local1080

noncomputable def s1104 : State :=
  ⟨1104, ((batch4.store.drop 144).take 24) ++ s1080.store, true⟩

private theorem local1104 : block m xs sevenCubeOps 1080 24 s1080 = s1104 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1104 : before m xs sevenCubeOps 1104 = s1104 :=
  join checked1080 local1104

noncomputable def s1128 : State :=
  ⟨1128, ((batch4.store.drop 120).take 24) ++ s1104.store, true⟩

private theorem local1128 : block m xs sevenCubeOps 1104 24 s1104 = s1128 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1128 : before m xs sevenCubeOps 1128 = s1128 :=
  join checked1104 local1128

noncomputable def s1152 : State :=
  ⟨1152, ((batch4.store.drop 96).take 24) ++ s1128.store, true⟩

private theorem local1152 : block m xs sevenCubeOps 1128 24 s1128 = s1152 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1152 : before m xs sevenCubeOps 1152 = s1152 :=
  join checked1128 local1152

noncomputable def s1176 : State :=
  ⟨1176, ((batch4.store.drop 72).take 24) ++ s1152.store, true⟩

private theorem local1176 : block m xs sevenCubeOps 1152 24 s1152 = s1176 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1176 : before m xs sevenCubeOps 1176 = s1176 :=
  join checked1152 local1176

noncomputable def s1200 : State :=
  ⟨1200, ((batch4.store.drop 48).take 24) ++ s1176.store, true⟩

private theorem local1200 : block m xs sevenCubeOps 1176 24 s1176 = s1200 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1200 : before m xs sevenCubeOps 1200 = s1200 :=
  join checked1176 local1200

noncomputable def s1224 : State :=
  ⟨1224, ((batch4.store.drop 24).take 24) ++ s1200.store, true⟩

private theorem local1224 : block m xs sevenCubeOps 1200 24 s1200 = s1224 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1224 : before m xs sevenCubeOps 1224 = s1224 :=
  join checked1200 local1224

noncomputable def s1248 : State :=
  ⟨1248, ((batch4.store.drop 0).take 24) ++ s1224.store, true⟩

private theorem local1248 : block m xs sevenCubeOps 1224 24 s1224 = s1248 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1248 : before m xs sevenCubeOps 1248 = s1248 :=
  join checked1224 local1248

#print axioms checked1248
end JetWords.CaseV01
