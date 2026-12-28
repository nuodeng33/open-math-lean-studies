module

public import StructureCompetition.PencilSelection.EndMatch

/-!
# Open conditions near the finite root

The height equation after scaling is continuous even at y = 0.
A sign crossing there suffices for existence. The admissible
neighborhood may shrink with the shift and separation.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable (D : Chart) (P : Prefix)

@[fun_prop] theorem wedge_continuous : Continuous (fun u : Pair × Pair => wedge u.1 u.2) := by
  unfold wedge
  fun_prop

@[fun_prop] theorem wedge_at {Z : Type*} [TopologicalSpace Z] {z : Z} {x y : Z → Pair}
    (hx : ContinuousAt x z) (hy : ContinuousAt y z) :
    ContinuousAt (fun w => wedge (x w) (y w)) z :=
  wedge_continuous.continuousAt.comp (f := fun w => (x w,y w)) (hx.prodMk_nhds hy)

@[fun_prop] theorem fiber_p : Continuous (fun x => (D.fiber P x).p) := by
  simp only [Chart.fiber,combineRows]
  fun_prop

@[fun_prop] theorem fiber_b : Continuous (fun x => (D.fiber P x).b) := by
  simp only [Chart.fiber,combineRows]
  fun_prop

@[fun_prop] theorem fiber_z : Continuous (fun x => (D.fiber P x).z) := by
  simp only [Chart.fiber,combineRows]
  fun_prop

@[fun_prop] theorem fiber_w : Continuous (fun x => (D.fiber P x).w) := by
  simp only [Chart.fiber,combineRows]
  fun_prop

@[fun_prop] theorem reverse_p : Continuous (fun x => (D.rev P x).p) := by
  simp only [Chart.rev,combineRows]
  fun_prop

@[fun_prop] theorem reverse_b : Continuous (fun x => (D.rev P x).b) := by
  simp only [Chart.rev,combineRows]
  fun_prop

@[fun_prop] theorem other_continuous {Z : Type*} [TopologicalSpace Z] {x b : Z → ℝ}
    (hx : Continuous x) (hb : Continuous b) :
    Continuous (fun z => D.other P (x z) (b z)) :=
  ((fiber_p D P).comp hx).mul hb

@[fun_prop] theorem edge_gap_continuous {y : ℝ} (h : (D.rev P y).p ≠ 0) :
    ContinuousAt (D.edgeGap P) y := by
  unfold Chart.edgeGap
  simp only [Chart.tail,crossTerm]
  fun_prop (disch := assumption)

@[fun_prop] theorem edge_line_continuous {y : ℝ} (h : (D.rev P y).p ≠ 0) :
    ContinuousAt (D.edgeLine P) y := by
  unfold Chart.edgeLine
  simp only [Chart.tail]
  fun_prop (disch := assumption)

@[fun_prop] theorem edge_height_continuous {y : ℝ} (h : (D.rev P y).p ≠ 0) :
    ContinuousAt (D.edgeHeight P) y := by
  unfold Chart.edgeHeight
  simp only [Chart.tail]
  fun_prop (disch := assumption)

theorem end_continuous (τ : ℝ) (z : Pair)
    (hd : z.1-τ ≠ 0) (hk : D.den P τ z.1 z.2 ≠ 0)
    (hp : (D.rev P (D.other P z.1 z.2)).p ≠ 0)
    (hw : wedge (D.fiber P z.1).b (D.rev P (D.other P z.1 z.2)).b ≠ 0) :
    ContinuousAt (fun u : Pair => D.remaining P τ u.1 u.2) z := by
  have hy : Continuous (fun u : Pair => D.other P u.1 u.2) :=
    other_continuous D P continuous_fst continuous_snd
  have hb : Continuous (fun u : Pair => D.den P τ u.1 u.2) :=
    continuous_const.sub (continuous_const.mul hy)
  have hmass : Continuous (D.mass P) := by
    unfold Chart.mass crossTerm
    exact (fiber_b D P).fst.mul (fiber_b D P).snd
  have h_fp : ContinuousAt (fun u : Pair => (D.fiber P u.1).p) z :=
    ((fiber_p D P).comp continuous_fst).continuousAt
  have h_fb : ContinuousAt (fun u : Pair => (D.fiber P u.1).b) z :=
    ((fiber_b D P).comp continuous_fst).continuousAt
  have h_fz : ContinuousAt (fun u : Pair => (D.fiber P u.1).z) z :=
    ((fiber_z D P).comp continuous_fst).continuousAt
  have h_fw : ContinuousAt (fun u : Pair => (D.fiber P u.1).w) z :=
    ((fiber_w D P).comp continuous_fst).continuousAt
  have h_rp : ContinuousAt (fun u : Pair => (D.rev P (D.other P u.1 u.2)).p) z :=
    ((reverse_p D P).comp hy).continuousAt
  have h_rb : ContinuousAt (fun u : Pair => (D.rev P (D.other P u.1 u.2)).b) z :=
    ((reverse_b D P).comp hy).continuousAt
  have h_mass : ContinuousAt (fun u : Pair => D.mass P u.1) z :=
    (hmass.comp continuous_fst).continuousAt
  have h_den : ContinuousAt (fun u : Pair => D.den P τ u.1 u.2) z := hb.continuousAt
  have hy₀ : ContinuousAt (fun u : Pair => D.other P u.1 u.2) z := hy.continuousAt
  have hr : ContinuousAt (fun u : Pair => D.rhs P τ u.1 u.2) z := by
    simp only [Chart.rhs]
    fun_prop (disch := assumption)
  have hi : ContinuousAt (fun u : Pair => D.firstScale P τ u.1 u.2) z := by
    unfold Chart.firstScale cLeft
    fun_prop (disch := assumption)
  have hj : ContinuousAt (fun u : Pair => D.lastScale P τ u.1 u.2) z := by
    unfold Chart.lastScale cRight
    fun_prop (disch := assumption)
  simp only [Chart.remaining]
  fun_prop (disch := assumption)

end
end StructureCompetition.PencilSelection
