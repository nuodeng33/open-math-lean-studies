import JetWords.Segments
import JetWords.CaseV00.Stage11
namespace JetWords.CaseV00
open ChapterSixVolume
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5500000

private def candidate12 := before m xs sevenConeOps 2263

/- A single proposed block supplies literal integers for this stage.
Only the slices of its store are used. The kernel checks each equality below. -/
private noncomputable def batch12 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``JetWords.start candidate12 2112 151)

noncomputable def s2136 : State :=
  ⟨2136, ((batch12.store.drop 127).take 24) ++ s2112.store, true⟩

private theorem local2136 : block m xs sevenConeOps 2112 24 s2112 = s2136 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked2136 : before m xs sevenConeOps 2136 = s2136 :=
  join checked2112 local2136

noncomputable def s2160 : State :=
  ⟨2160, ((batch12.store.drop 103).take 24) ++ s2136.store, true⟩

private theorem local2160 : block m xs sevenConeOps 2136 24 s2136 = s2160 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked2160 : before m xs sevenConeOps 2160 = s2160 :=
  join checked2136 local2160

noncomputable def s2184 : State :=
  ⟨2184, ((batch12.store.drop 79).take 24) ++ s2160.store, true⟩

private theorem local2184 : block m xs sevenConeOps 2160 24 s2160 = s2184 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked2184 : before m xs sevenConeOps 2184 = s2184 :=
  join checked2160 local2184

noncomputable def s2208 : State :=
  ⟨2208, ((batch12.store.drop 55).take 24) ++ s2184.store, true⟩

private theorem local2208 : block m xs sevenConeOps 2184 24 s2184 = s2208 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked2208 : before m xs sevenConeOps 2208 = s2208 :=
  join checked2184 local2208

noncomputable def s2232 : State :=
  ⟨2232, ((batch12.store.drop 31).take 24) ++ s2208.store, true⟩

private theorem local2232 : block m xs sevenConeOps 2208 24 s2208 = s2232 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked2232 : before m xs sevenConeOps 2232 = s2232 :=
  join checked2208 local2232

noncomputable def s2256 : State :=
  ⟨2256, ((batch12.store.drop 7).take 24) ++ s2232.store, true⟩

private theorem local2256 : block m xs sevenConeOps 2232 24 s2232 = s2256 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked2256 : before m xs sevenConeOps 2256 = s2256 :=
  join checked2232 local2256

noncomputable def s2263 : State :=
  ⟨2263, ((batch12.store.drop 0).take 7) ++ s2256.store, true⟩

private theorem local2263 : block m xs sevenConeOps 2256 7 s2256 = s2263 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked2263 : before m xs sevenConeOps 2263 = s2263 :=
  join checked2256 local2263

#print axioms checked2263
end JetWords.CaseV00
