module

public import StructureCompetition.SevenMarks.Velocity

/-! SEVEN-MARK-BOUND-CHECK. Full rank of the actual 43-variable target excludes vertical tangents. -/
@[expose] public section
namespace StructureCompetition.SevenMarks
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open StructureCompetition.SignedGluing
open scoped Polynomial
noncomputable section

variable {d : Data} {m n : Marking} {v w : Point}

theorem Data.full.kernel (h : d.full m n)
    (left : SevenMarks.stationary d.curve m v) (right : SevenMarks.stationary d.curve n w) : v = 0 ∧ w = 0 := by
  obtain ⟨_,_,hd,L,hL,inj⟩ := h
  have sx := straight_derivative (loc m) v
  have sz := straight_derivative (loc n) w
  have sep : separation (side m) (side n) (straight (loc m) v 0) (straight (loc n) w 0) ≠ 0 := by
    simpa [straight] using separate_centers hd
  have out := d.stationary (solve_stationary d.curve sx.differentiableAt sz.differentiableAt
    sep left right)
  let path : ℝ → Source := fun t => (0,straight (loc m) v t,straight (loc n) w t)
  have at0 : path 0 = centerPoint m n := by simp [path,straight,centerPoint]
  have direction : HasDerivAt path (0,v,w) 0 :=
    (hasDerivAt_const (0:ℝ) (0:Background)).prodMk (sx.prodMk sz)
  rw [←at0] at hL
  have drv := hL.comp_hasDerivAt 0 direction
  have same : (d.programMap (side m) (side n)) ∘ path = fun t =>
      (d.fit (solveLevels d.curve.axes d.curve.W (side m) (side n)
        (straight (loc m) v t) (straight (loc n) w t))).ordinary := by
    simp only [Function.comp_def,programMap,evaluateChart,path,d.move_zero]
  rw [same] at drv
  have zero : (0,v,w) = (0:Source) := inj ((drv.unique out).trans (map_zero L).symm)
  exact ⟨congrArg (fun p : Source => p.2.1) zero,congrArg (fun p : Source => p.2.2) zero⟩

theorem Data.full.usable (h : d.full m n) : m ∈ d.curve.usable ∧ n ∈ d.curve.usable := by
  have hm := h.1
  have hn := h.2.1
  exact ⟨⟨hm,regular_of_trivial hm (fun _ hv => (h.kernel hv (stationary_zero hn)).1)⟩,
    ⟨hn,regular_of_trivial hn (fun _ hw => (h.kernel (stationary_zero hm) hw).2)⟩⟩

theorem Data.full.output (h : d.full m n) (hh : d.P.h ≠ 0) :
    d.programMap (side m) (side n) (centerPoint m n) = d.ordinary ∧
      ∃ S, Program initial 7 S ∧ d.Y ∈ S := by
  have sep := separate_centers h.2.2.1
  have real := d.chart_real (side m) (side n) (centerPoint m n) sep
    (by simpa only [centerPoint,move_zero] using hh)
  have eq := Data.chart_center h.1 h.2.1 h.2.2.1
  rw [eq] at real
  exact ⟨congrArg Data.ordinary eq,real⟩

end
end StructureCompetition.SevenMarks
