import JetWords.Segments
import JetWords.CaseV01.Stage06
namespace JetWords.CaseV01
open ChapterSixVolume
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5500000

private def candidate7 := before m xs sevenCubeOps 2107

/- A single proposed block supplies literal integers for this stage.
Only the slices of its store are used. The kernel checks each equality below. -/
private noncomputable def batch7 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``JetWords.start candidate7 1872 235)

noncomputable def s1896 : State :=
  ⟨1896, ((batch7.store.drop 211).take 24) ++ s1872.store, true⟩

private theorem local1896 : block m xs sevenCubeOps 1872 24 s1872 = s1896 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1896 : before m xs sevenCubeOps 1896 = s1896 :=
  join checked1872 local1896

noncomputable def s1920 : State :=
  ⟨1920, ((batch7.store.drop 187).take 24) ++ s1896.store, true⟩

private theorem local1920 : block m xs sevenCubeOps 1896 24 s1896 = s1920 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1920 : before m xs sevenCubeOps 1920 = s1920 :=
  join checked1896 local1920

noncomputable def s1944 : State :=
  ⟨1944, ((batch7.store.drop 163).take 24) ++ s1920.store, true⟩

private theorem local1944 : block m xs sevenCubeOps 1920 24 s1920 = s1944 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1944 : before m xs sevenCubeOps 1944 = s1944 :=
  join checked1920 local1944

noncomputable def s1968 : State :=
  ⟨1968, ((batch7.store.drop 139).take 24) ++ s1944.store, true⟩

private theorem local1968 : block m xs sevenCubeOps 1944 24 s1944 = s1968 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1968 : before m xs sevenCubeOps 1968 = s1968 :=
  join checked1944 local1968

noncomputable def s1992 : State :=
  ⟨1992, ((batch7.store.drop 115).take 24) ++ s1968.store, true⟩

private theorem local1992 : block m xs sevenCubeOps 1968 24 s1968 = s1992 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1992 : before m xs sevenCubeOps 1992 = s1992 :=
  join checked1968 local1992

noncomputable def s2016 : State :=
  ⟨2016, ((batch7.store.drop 91).take 24) ++ s1992.store, true⟩

private theorem local2016 : block m xs sevenCubeOps 1992 24 s1992 = s2016 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked2016 : before m xs sevenCubeOps 2016 = s2016 :=
  join checked1992 local2016

noncomputable def s2040 : State :=
  ⟨2040, ((batch7.store.drop 67).take 24) ++ s2016.store, true⟩

private theorem local2040 : block m xs sevenCubeOps 2016 24 s2016 = s2040 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked2040 : before m xs sevenCubeOps 2040 = s2040 :=
  join checked2016 local2040

noncomputable def s2064 : State :=
  ⟨2064, ((batch7.store.drop 43).take 24) ++ s2040.store, true⟩

private theorem local2064 : block m xs sevenCubeOps 2040 24 s2040 = s2064 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked2064 : before m xs sevenCubeOps 2064 = s2064 :=
  join checked2040 local2064

noncomputable def s2088 : State :=
  ⟨2088, ((batch7.store.drop 19).take 24) ++ s2064.store, true⟩

private theorem local2088 : block m xs sevenCubeOps 2064 24 s2064 = s2088 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked2088 : before m xs sevenCubeOps 2088 = s2088 :=
  join checked2064 local2088

noncomputable def s2107 : State :=
  ⟨2107, ((batch7.store.drop 0).take 19) ++ s2088.store, true⟩

private theorem local2107 : block m xs sevenCubeOps 2088 19 s2088 = s2107 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked2107 : before m xs sevenCubeOps 2107 = s2107 :=
  join checked2088 local2107

#print axioms checked2107
end JetWords.CaseV01
