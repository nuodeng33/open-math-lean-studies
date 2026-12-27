import JetWords.Segments
import JetWords.CaseV01.Stage05
namespace JetWords.CaseV01
open ChapterSixVolume
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5500000

private def candidate6 := before m xs sevenCubeOps 1872

/- A single proposed block supplies literal integers for this stage.
Only the slices of its store are used. The kernel checks each equality below. -/
private noncomputable def batch6 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``JetWords.start candidate6 1560 312)

noncomputable def s1584 : State :=
  ⟨1584, ((batch6.store.drop 288).take 24) ++ s1560.store, true⟩

private theorem local1584 : block m xs sevenCubeOps 1560 24 s1560 = s1584 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1584 : before m xs sevenCubeOps 1584 = s1584 :=
  join checked1560 local1584

noncomputable def s1608 : State :=
  ⟨1608, ((batch6.store.drop 264).take 24) ++ s1584.store, true⟩

private theorem local1608 : block m xs sevenCubeOps 1584 24 s1584 = s1608 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1608 : before m xs sevenCubeOps 1608 = s1608 :=
  join checked1584 local1608

noncomputable def s1632 : State :=
  ⟨1632, ((batch6.store.drop 240).take 24) ++ s1608.store, true⟩

private theorem local1632 : block m xs sevenCubeOps 1608 24 s1608 = s1632 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1632 : before m xs sevenCubeOps 1632 = s1632 :=
  join checked1608 local1632

noncomputable def s1656 : State :=
  ⟨1656, ((batch6.store.drop 216).take 24) ++ s1632.store, true⟩

private theorem local1656 : block m xs sevenCubeOps 1632 24 s1632 = s1656 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1656 : before m xs sevenCubeOps 1656 = s1656 :=
  join checked1632 local1656

noncomputable def s1680 : State :=
  ⟨1680, ((batch6.store.drop 192).take 24) ++ s1656.store, true⟩

private theorem local1680 : block m xs sevenCubeOps 1656 24 s1656 = s1680 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1680 : before m xs sevenCubeOps 1680 = s1680 :=
  join checked1656 local1680

noncomputable def s1704 : State :=
  ⟨1704, ((batch6.store.drop 168).take 24) ++ s1680.store, true⟩

private theorem local1704 : block m xs sevenCubeOps 1680 24 s1680 = s1704 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1704 : before m xs sevenCubeOps 1704 = s1704 :=
  join checked1680 local1704

noncomputable def s1728 : State :=
  ⟨1728, ((batch6.store.drop 144).take 24) ++ s1704.store, true⟩

private theorem local1728 : block m xs sevenCubeOps 1704 24 s1704 = s1728 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1728 : before m xs sevenCubeOps 1728 = s1728 :=
  join checked1704 local1728

noncomputable def s1752 : State :=
  ⟨1752, ((batch6.store.drop 120).take 24) ++ s1728.store, true⟩

private theorem local1752 : block m xs sevenCubeOps 1728 24 s1728 = s1752 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1752 : before m xs sevenCubeOps 1752 = s1752 :=
  join checked1728 local1752

noncomputable def s1776 : State :=
  ⟨1776, ((batch6.store.drop 96).take 24) ++ s1752.store, true⟩

private theorem local1776 : block m xs sevenCubeOps 1752 24 s1752 = s1776 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1776 : before m xs sevenCubeOps 1776 = s1776 :=
  join checked1752 local1776

noncomputable def s1800 : State :=
  ⟨1800, ((batch6.store.drop 72).take 24) ++ s1776.store, true⟩

private theorem local1800 : block m xs sevenCubeOps 1776 24 s1776 = s1800 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1800 : before m xs sevenCubeOps 1800 = s1800 :=
  join checked1776 local1800

noncomputable def s1824 : State :=
  ⟨1824, ((batch6.store.drop 48).take 24) ++ s1800.store, true⟩

private theorem local1824 : block m xs sevenCubeOps 1800 24 s1800 = s1824 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1824 : before m xs sevenCubeOps 1824 = s1824 :=
  join checked1800 local1824

noncomputable def s1848 : State :=
  ⟨1848, ((batch6.store.drop 24).take 24) ++ s1824.store, true⟩

private theorem local1848 : block m xs sevenCubeOps 1824 24 s1824 = s1848 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1848 : before m xs sevenCubeOps 1848 = s1848 :=
  join checked1824 local1848

noncomputable def s1872 : State :=
  ⟨1872, ((batch6.store.drop 0).take 24) ++ s1848.store, true⟩

private theorem local1872 : block m xs sevenCubeOps 1848 24 s1848 = s1872 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1872 : before m xs sevenCubeOps 1872 = s1872 :=
  join checked1848 local1872

#print axioms checked1872
end JetWords.CaseV01
