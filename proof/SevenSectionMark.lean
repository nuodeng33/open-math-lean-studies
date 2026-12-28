module

public import SevenSectionBackground
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-! The positive first component fixes the exchange of the two arms. -/
namespace Chapter10.WeakJacobian.Paper.SquareChart
open Filter Topology
open StructureCompetition.PencilSelection (Prefix Rows polar)
open StructureCompetition.SignedGluing StructureCompetition.SevenMarks
noncomputable section
set_option maxHeartbeats 2000000

def selected (d : Data) (t : ℝ) : Marking :=
  let r := d.curve.atRow t
  (some t,recover r (left d.curve.axes r / r 1))

def armGuard (d : Data) (t : ℝ) :=
  d.P.h ≠ 0 ∧ 0 < d.curve.atRow t 0 ∧ d.curve.atRow t 1 ≠ 0

theorem selected_mem {d : Data} {t : ℝ} (h : armGuard d t) (pos : some t ∈ d.positions) :
    selected d t ∈ d.curve.markings := by
  rw [d.position_eq h.1] at pos
  change d.curve.marked t at pos
  obtain ⟨z,hz⟩ := pos
  have tests := square_tests (s := d.curve.axes) h.1 z
  rw [← hz] at tests
  exact ⟨recover_left (s := d.curve.axes) h.1 h.2.1 h.2.2 tests.1 tests.2.2,
    Or.inl (Real.sqrt_pos.mpr h.2.1)⟩

def markPoint (u : Raw45 → ℝ) (z : Raw45) := loc (selected (rawData z) (u z))

theorem row_smooth {x : Raw45} {u : Raw45 → ℝ} (hu : DifferentiableAt ℝ u x)
    (k : Fin 6) :
    DifferentiableAt ℝ (fun z => (rawData z).curve.atRow (u z) k) x := by
  have hd : DifferentiableAt ℝ (fun z : Raw45 × ℝ =>
      (rawData z.1).curve.atRow z.2 k) (x,u x) := by
    fin_cases k <;> simp_rw [rawCurveRows] <;>
      simp only [rowsVector,squareTest,sqRows,Rows.combine,polar,combined,mixedRows,
        rawPrefix,Prefix.u,Prefix.v,Prefix.h] <;> norm_num <;> fun_prop
  have together : DifferentiableAt ℝ (fun z => (z,u z)) x :=
    differentiableAt_id.prodMk hu
  have composite := hd.comp (f := fun z => (z,u z)) x together
  exact composite

theorem prefix_h_smooth (x : Raw45) :
    DifferentiableAt ℝ (fun z => (rawData z).P.h) x := by
  simp only [rawData,rawPrefix,Prefix.h,Prefix.u,Prefix.v]
  fun_prop

theorem guard_near {x : Raw45} {u : Raw45 → ℝ} (hu : DifferentiableAt ℝ u x)
    (h : armGuard (rawData x) (u x)) :
    ∀ᶠ z in 𝓝 x, armGuard (rawData z) (u z) :=
  ((prefix_h_smooth x).continuousAt.eventually (isOpen_ne.mem_nhds h.1)).and
    (((row_smooth hu 0).continuousAt.eventually (Ioi_mem_nhds h.2.1)).and
      ((row_smooth hu 1).continuousAt.eventually (isOpen_ne.mem_nhds h.2.2)))

theorem markPoint_smooth {x : Raw45} {u : Raw45 → ℝ} (hu : DifferentiableAt ℝ u x)
    (h : armGuard (rawData x) (u x)) : DifferentiableAt ℝ (markPoint u) x := by
  let r (i : Fin 6) (z : Raw45) := (rawData z).curve.atRow (u z) i
  have hr (i : Fin 6) : DifferentiableAt ℝ (r i) x := row_smooth hu i
  have hs := (hr 0).sqrt h.2.1.ne'
  have hx : Real.sqrt (r 0 x) ≠ 0 := (Real.sqrt_pos.mpr h.2.1).ne'
  have hd : DifferentiableAt ℝ
      (fun z => D (rawData z).curve.axes ((rawData z).curve.atRow (u z))) x :=
    ((differentiableAt_const (2:ℝ) |>.mul (prefix_h_smooth x)).inv
      (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) h.1)).mul
        (((hr 1).mul (hr 2)).sub (((differentiableAt_const (2:ℝ)).mul (hr 0)).mul (hr 5)))
  have ha : DifferentiableAt ℝ (fun z => (rawData z).P.u) x := by
    simp only [rawData,rawPrefix,Prefix.u]
    fun_prop
  have hl : DifferentiableAt ℝ
      (fun z => left (rawData z).curve.axes ((rawData z).curve.atRow (u z))) x :=
    ((hr 0).mul (hr 3)).add (ha.mul hd)
  have hden := (differentiableAt_const (2:ℝ)).mul hs
  have den : 2 * Real.sqrt (r 0 x) ≠ 0 := mul_ne_zero (by norm_num) hx
  change DifferentiableAt ℝ (fun z => (u z,quadVector (selected (rawData z) (u z)).2)) x
  refine hu.prodMk ?_
  apply differentiableAt_pi.mpr
  intro i
  fin_cases i
  · exact hs
  · change DifferentiableAt ℝ
      (fun z => left (rawData z).curve.axes ((rawData z).curve.atRow (u z)) /
        r 1 z / Real.sqrt (r 0 z)) x
    simp only [div_eq_mul_inv]
    have diff := (hl.mul ((hr 1).inv h.2.2)).mul (hs.inv hx)
    exact diff
  · change DifferentiableAt ℝ (fun z => r 1 z / (2 * Real.sqrt (r 0 z))) x
    simp only [div_eq_mul_inv]
    have diff := (hr 1).mul (hden.inv den)
    exact diff
  · change DifferentiableAt ℝ (fun z => r 2 z / (2 * Real.sqrt (r 0 z))) x
    simp only [div_eq_mul_inv]
    have diff := (hr 2).mul (hden.inv den)
    exact diff

#print axioms selected_mem
#print axioms markPoint_smooth
end
end Chapter10.WeakJacobian.Paper.SquareChart
