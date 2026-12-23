module

public import StructureCompetition.SignedGluing.SmoothOld

/-!
# Differentiating both visible sides of the square relation

FIVE-JOINT.md §2. Only the six visible rows enter the reconstruction.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {P : E → Prefix}

theorem smooth_six {a b c d e f : E → ℝ}
    (ha : ContDiffAt ℝ 1 a x) (hb : ContDiffAt ℝ 1 b x)
    (hc : ContDiffAt ℝ 1 c x) (hd : ContDiffAt ℝ 1 d x)
    (he : ContDiffAt ℝ 1 e x) (hf : ContDiffAt ℝ 1 f x) :
    ContDiffAt ℝ 1 (fun y => rowsVector ⟨a y,b y,c y,d y,e y,f y⟩) x := by
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact ha
  · exact hb
  · exact hc
  · exact hd
  · exact he
  exact hf

theorem SmoothPrefix.sq (h : SmoothPrefix x P) {v : E → Four} (hv : ContDiffAt ℝ 1 v x) :
    ContDiffAt ℝ 1 (fun y => rowsVector (sqRows (P y) (readQuad (v y)))) x := by
  have j := contDiffAt_pi.mp hv
  have a := j 0
  have b := j 1
  have c := j 2
  have d := j 3
  exact smooth_six (a.mul a) ((a.mul c).add (a.mul c)) ((a.mul d).add (a.mul d))
    (((b.mul c).add (b.mul c)).sub ((h.u.mul b).mul b))
    (((b.mul d).add (b.mul d)).sub ((h.v.mul b).mul b))
    (((c.mul d).add (c.mul d)).sub ((h.h.mul b).mul b))

theorem smooth_combine {u v : E → Rows}
    (hu : ContDiffAt ℝ 1 (fun y => rowsVector (u y)) x)
    (hv : ContDiffAt ℝ 1 (fun y => rowsVector (v y)) x) (a b : ℝ) :
    ContDiffAt ℝ 1 (fun y => rowsVector ((u y).combine (v y) a b)) x := by
  have eq : (fun y => rowsVector ((u y).combine (v y) a b)) =
      (fun y => a • rowsVector (u y) + b • rowsVector (v y)) := by
    funext y i
    fin_cases i <;> rfl
  rw [eq]
  exact (hu.const_smul a).add (hv.const_smul b)

theorem smooth_read {v : E → Six} (hv : ContDiffAt ℝ 1 v x) :
    ContDiffAt ℝ 1 (fun y => rowsVector (readRows (v y))) x := by
  simpa only [read_rows] using hv

theorem SmoothPrefix.test (h : SmoothPrefix x P) {v : E → Coords} (hv : ContDiffAt ℝ 1 v x) :
    ContDiffAt ℝ 1 (fun y => rowsVector (readSquare (P y) (v y))) x :=
  smooth_combine (h.sq hv.fst) (smooth_read hv.snd.fst) 1 (-4)

theorem SmoothPrefix.restore (h : SmoothPrefix x P) {v : E → Four} {r : E → Six}
    (hv : ContDiffAt ℝ 1 v x) (hr : ContDiffAt ℝ 1 r x) :
    ContDiffAt ℝ 1 (fun y =>
      rowsVector (fromSquare (P y) (readQuad (v y)) (readRows (r y)))) x :=
  smooth_combine (h.sq hv) (smooth_read hr) (1/4) (-1/4)

end
end StructureCompetition.SignedGluing
