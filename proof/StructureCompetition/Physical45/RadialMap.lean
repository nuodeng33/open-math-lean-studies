module

public import StructureCompetition.Physical45.RadialOutcomes

/-! A straight line in the nine free cubic slots and its equations in the nilpotent table. -/
@[expose] public section
namespace StructureCompetition.Physical45.Radial
open Set Filter Topology Transition45
noncomputable section

open scoped ContDiff

def slice : Normal → Active :=
  (fun z : Marks45.TableEntries × Marks45.Chart => Marks45.model z.1 z.2) ∘
    (fun x : Normal => ((0 : Marks45.TableEntries),chart x))

def system (d : Cubic) (q : ℝ × Normal) : Active := slice q.2 - q.1 • nil d

lemma nil_shift (w d : Cubic) (t : ℝ) : nil (w + t • d) = nil w + t • nil d := by
  ext i
  simp only [nil,Pi.add_apply,Pi.smul_apply]
  split <;> simp

lemma root_shift (w d : Cubic) (t : ℝ) (x : Normal) :
    system d (t,x) = nil w ↔ slice x = nil (w + t • d) := by
  rw [nil_shift,system]
  exact sub_eq_iff_eq_add

set_option maxHeartbeats 700000 in
lemma slice_smooth : ContDiff ℝ ω slice := by
  have h : ContDiff ℝ ω (fun x : Normal => ((0 : Marks45.TableEntries),chart x)) :=
    contDiff_const.prodMk chart_smooth
  exact Marks45.model_smooth.comp h

lemma system_smooth (d : Cubic) : ContDiff ℝ ω (system d) :=
  (slice_smooth.comp contDiff_snd).sub (contDiff_fst.smul contDiff_const)

lemma regular_system {x : Normal} {d : Cubic} (reg : Marks45.Regular slice x) :
    Regular (system d) (0,x) := by
  rw [regular_iff_slice ((system_smooth _).differentiable (by simp) _)]
  simpa only [system,zero_smul,sub_zero] using reg

lemma regular_zero (y : Center) {x : Normal} (reg : Marks45.Regular slice x) :
    Regular (y.physicalMap chart) (0,x) := by
  rw [regular_iff_slice (y.path_smooth.differentiable (by simp) _)]
  rw [show (fun a : Normal => y.physicalMap chart (0,a)) = slice from funext y.nil_chart]
  exact reg

lemma shifted_top {w d : Cubic} (hw : w 9 = 4) (hd : d 9 = 0) (t : ℝ) :
    (w + t • d) 9 = 4 := by simp [hw,hd]

end
end StructureCompetition.Physical45.Radial
