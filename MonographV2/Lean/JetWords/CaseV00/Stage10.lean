import JetWords.Segments
import JetWords.CaseV00.Stage09
namespace JetWords.CaseV00
open ChapterSixVolume
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5500000

private def candidate10 := before m xs sevenConeOps 1920

/- A single proposed block supplies literal integers for this stage.
Only the slices of its store are used. The kernel checks each equality below. -/
private noncomputable def batch10 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``JetWords.start candidate10 1728 192)

noncomputable def s1752 : State :=
  ⟨1752, ((batch10.store.drop 168).take 24) ++ s1728.store, true⟩

private theorem local1752 : block m xs sevenConeOps 1728 24 s1728 = s1752 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1752 : before m xs sevenConeOps 1752 = s1752 :=
  join checked1728 local1752

noncomputable def s1776 : State :=
  ⟨1776, ((batch10.store.drop 144).take 24) ++ s1752.store, true⟩

private theorem local1776 : block m xs sevenConeOps 1752 24 s1752 = s1776 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1776 : before m xs sevenConeOps 1776 = s1776 :=
  join checked1752 local1776

noncomputable def s1800 : State :=
  ⟨1800, ((batch10.store.drop 120).take 24) ++ s1776.store, true⟩

private theorem local1800 : block m xs sevenConeOps 1776 24 s1776 = s1800 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1800 : before m xs sevenConeOps 1800 = s1800 :=
  join checked1776 local1800

noncomputable def s1824 : State :=
  ⟨1824, ((batch10.store.drop 96).take 24) ++ s1800.store, true⟩

private theorem local1824 : block m xs sevenConeOps 1800 24 s1800 = s1824 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1824 : before m xs sevenConeOps 1824 = s1824 :=
  join checked1800 local1824

noncomputable def s1848 : State :=
  ⟨1848, ((batch10.store.drop 72).take 24) ++ s1824.store, true⟩

private theorem local1848 : block m xs sevenConeOps 1824 24 s1824 = s1848 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1848 : before m xs sevenConeOps 1848 = s1848 :=
  join checked1824 local1848

noncomputable def s1872 : State :=
  ⟨1872, ((batch10.store.drop 48).take 24) ++ s1848.store, true⟩

private theorem local1872 : block m xs sevenConeOps 1848 24 s1848 = s1872 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1872 : before m xs sevenConeOps 1872 = s1872 :=
  join checked1848 local1872

noncomputable def s1896 : State :=
  ⟨1896, ((batch10.store.drop 24).take 24) ++ s1872.store, true⟩

private theorem local1896 : block m xs sevenConeOps 1872 24 s1872 = s1896 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1896 : before m xs sevenConeOps 1896 = s1896 :=
  join checked1872 local1896

noncomputable def s1920 : State :=
  ⟨1920, ((batch10.store.drop 0).take 24) ++ s1896.store, true⟩

private theorem local1920 : block m xs sevenConeOps 1896 24 s1896 = s1920 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1920 : before m xs sevenConeOps 1920 = s1920 :=
  join checked1896 local1920

#print axioms checked1920
end JetWords.CaseV00
