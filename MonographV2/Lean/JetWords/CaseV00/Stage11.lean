import JetWords.Segments
import JetWords.CaseV00.Stage10
namespace JetWords.CaseV00
open ChapterSixVolume
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5500000

private def candidate11 := before m xs sevenConeOps 2112

/- A single proposed block supplies literal integers for this stage.
Only the slices of its store are used. The kernel checks each equality below. -/
private noncomputable def batch11 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``JetWords.start candidate11 1920 192)

noncomputable def s1944 : State :=
  ⟨1944, ((batch11.store.drop 168).take 24) ++ s1920.store, true⟩

private theorem local1944 : block m xs sevenConeOps 1920 24 s1920 = s1944 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1944 : before m xs sevenConeOps 1944 = s1944 :=
  join checked1920 local1944

noncomputable def s1968 : State :=
  ⟨1968, ((batch11.store.drop 144).take 24) ++ s1944.store, true⟩

private theorem local1968 : block m xs sevenConeOps 1944 24 s1944 = s1968 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1968 : before m xs sevenConeOps 1968 = s1968 :=
  join checked1944 local1968

noncomputable def s1992 : State :=
  ⟨1992, ((batch11.store.drop 120).take 24) ++ s1968.store, true⟩

private theorem local1992 : block m xs sevenConeOps 1968 24 s1968 = s1992 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1992 : before m xs sevenConeOps 1992 = s1992 :=
  join checked1968 local1992

noncomputable def s2016 : State :=
  ⟨2016, ((batch11.store.drop 96).take 24) ++ s1992.store, true⟩

private theorem local2016 : block m xs sevenConeOps 1992 24 s1992 = s2016 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked2016 : before m xs sevenConeOps 2016 = s2016 :=
  join checked1992 local2016

noncomputable def s2040 : State :=
  ⟨2040, ((batch11.store.drop 72).take 24) ++ s2016.store, true⟩

private theorem local2040 : block m xs sevenConeOps 2016 24 s2016 = s2040 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked2040 : before m xs sevenConeOps 2040 = s2040 :=
  join checked2016 local2040

noncomputable def s2064 : State :=
  ⟨2064, ((batch11.store.drop 48).take 24) ++ s2040.store, true⟩

private theorem local2064 : block m xs sevenConeOps 2040 24 s2040 = s2064 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked2064 : before m xs sevenConeOps 2064 = s2064 :=
  join checked2040 local2064

noncomputable def s2088 : State :=
  ⟨2088, ((batch11.store.drop 24).take 24) ++ s2064.store, true⟩

private theorem local2088 : block m xs sevenConeOps 2064 24 s2064 = s2088 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked2088 : before m xs sevenConeOps 2088 = s2088 :=
  join checked2064 local2088

noncomputable def s2112 : State :=
  ⟨2112, ((batch11.store.drop 0).take 24) ++ s2088.store, true⟩

private theorem local2112 : block m xs sevenConeOps 2088 24 s2088 = s2112 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked2112 : before m xs sevenConeOps 2112 = s2112 :=
  join checked2088 local2112

#print axioms checked2112
end JetWords.CaseV00
