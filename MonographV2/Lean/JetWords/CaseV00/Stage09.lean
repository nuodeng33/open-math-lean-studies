import JetWords.Segments
import JetWords.CaseV00.Stage08
namespace JetWords.CaseV00
open ChapterSixVolume
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5500000

private def candidate9 := before m xs sevenConeOps 1728

/- A single proposed block supplies literal integers for this stage.
Only the slices of its store are used. The kernel checks each equality below. -/
private noncomputable def batch9 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``JetWords.start candidate9 1536 192)

noncomputable def s1560 : State :=
  ⟨1560, ((batch9.store.drop 168).take 24) ++ s1536.store, true⟩

private theorem local1560 : block m xs sevenConeOps 1536 24 s1536 = s1560 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1560 : before m xs sevenConeOps 1560 = s1560 :=
  join checked1536 local1560

noncomputable def s1584 : State :=
  ⟨1584, ((batch9.store.drop 144).take 24) ++ s1560.store, true⟩

private theorem local1584 : block m xs sevenConeOps 1560 24 s1560 = s1584 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1584 : before m xs sevenConeOps 1584 = s1584 :=
  join checked1560 local1584

noncomputable def s1608 : State :=
  ⟨1608, ((batch9.store.drop 120).take 24) ++ s1584.store, true⟩

private theorem local1608 : block m xs sevenConeOps 1584 24 s1584 = s1608 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1608 : before m xs sevenConeOps 1608 = s1608 :=
  join checked1584 local1608

noncomputable def s1632 : State :=
  ⟨1632, ((batch9.store.drop 96).take 24) ++ s1608.store, true⟩

private theorem local1632 : block m xs sevenConeOps 1608 24 s1608 = s1632 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1632 : before m xs sevenConeOps 1632 = s1632 :=
  join checked1608 local1632

noncomputable def s1656 : State :=
  ⟨1656, ((batch9.store.drop 72).take 24) ++ s1632.store, true⟩

private theorem local1656 : block m xs sevenConeOps 1632 24 s1632 = s1656 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1656 : before m xs sevenConeOps 1656 = s1656 :=
  join checked1632 local1656

noncomputable def s1680 : State :=
  ⟨1680, ((batch9.store.drop 48).take 24) ++ s1656.store, true⟩

private theorem local1680 : block m xs sevenConeOps 1656 24 s1656 = s1680 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1680 : before m xs sevenConeOps 1680 = s1680 :=
  join checked1656 local1680

noncomputable def s1704 : State :=
  ⟨1704, ((batch9.store.drop 24).take 24) ++ s1680.store, true⟩

private theorem local1704 : block m xs sevenConeOps 1680 24 s1680 = s1704 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1704 : before m xs sevenConeOps 1704 = s1704 :=
  join checked1680 local1704

noncomputable def s1728 : State :=
  ⟨1728, ((batch9.store.drop 0).take 24) ++ s1704.store, true⟩

private theorem local1728 : block m xs sevenConeOps 1704 24 s1704 = s1728 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1728 : before m xs sevenConeOps 1728 = s1728 :=
  join checked1704 local1728

#print axioms checked1728
end JetWords.CaseV00
