import SevenSectionRank
import StructureCompetition.SevenMarks.Ambient

/-! Recover the chart coordinates of any pair from a moving weak point. -/
namespace Chapter10.WeakJacobian.Paper.SquareChart
open Filter Topology
open StructureCompetition.PencilSelection (Rows productRows)
open StructureCompetition.SignedGluing StructureCompetition.SevenMarks
noncomputable section
set_option maxHeartbeats 1900000

def background (d : Data) : Background :=
  (![d.P.d,d.P.e,d.P.h6,d.P.h5,d.P.h4,d.P.h3,d.P.h2,d.P.h1],
    d.a.1,d.W,d.a.2.2,d.oldG,d.oldY)

def splice (b d : Data) : Data :=
  ⟨d.P,(d.a.1,b.a.2.1,d.a.2.2),d.W,b.N,d.oldG,d.oldY⟩

private theorem translate {A : Type} [AddCommGroup A] (x y : A) : x+(y-x)=y := by
  rw [add_comm,sub_add_cancel]

theorem move_to (b d : Data) :
    b.move (background d - background b) = splice b d := by
  simp [Data.move,background,splice,perturb,translate]

theorem rows_to (A : Rows) (u : ℝ) (x z : Six) :
    x + (1/4:ℝ) • (rowsVector (A.combine (readRows x) u (-4)) -
      rowsVector (A.combine (readRows z) u (-4))) = z := by
  funext i
  fin_cases i <;> simp [Rows.combine,readRows,rowsVector] <;> ring

theorem fit_to (b d : Data) : (splice b d).fit d.curve.levels = d := by
  have t : b.a.2.1 + (1/4:ℝ) • ((splice b d).curve.base - d.curve.base) = d.a.2.1 :=
    rows_to (sqRows d.P (readQuad d.a.1)) 1 b.a.2.1 d.a.2.1
  have u : b.N + (1/4:ℝ) • ((splice b d).curve.step - d.curve.step) = d.N :=
    rows_to (productRows d.P (readQuad d.a.1) d.w) 2 b.N d.N
  change Data.mk d.P (d.a.1,b.a.2.1 + (1/4:ℝ) • ((splice b d).curve.base - d.curve.base),
      d.a.2.2) d.W (b.N + (1/4:ℝ) • ((splice b d).curve.step - d.curve.step)) d.oldG d.oldY = d
  rw [t,u]

theorem chart_exact (b d : Data) (m n : Marking)
    (hm : m ∈ d.curve.markings) (hn : n ∈ d.curve.markings) (hd : m.1 ≠ n.1) :
    b.evaluateChart (side m) (side n)
      (background d - background b,loc m,loc n) = d := by
  simp only [Data.evaluateChart,move_to]
  change (splice b d).fit (solveLevels d.curve.axes d.curve.W
    (side m) (side n) (loc m) (loc n)) = d
  rw [recover_center hm hn hd,fit_to]

theorem full_of_section (d : Data) (m n : Marking) (g : Target → Source)
    (hm : m ∈ d.curve.markings) (hn : n ∈ d.curve.markings) (hd : m.1 ≠ n.1)
    (hg : DifferentiableAt ℝ g d.ordinary)
    (hx : g d.ordinary = centerPoint m n)
    (h : ∀ᶠ y in 𝓝 d.ordinary, d.programMap (side m) (side n) (g y) = y) :
    d.full m n := by
  have df := (d.analytic (centerPoint m n) (side m) (side n) (separate_centers hd)).differentiableAt
  exact ⟨hm,hn,hd,_,df.hasFDerivAt,rank_of_section _ g _ _ (source_dim.trans target_dim.symm)
    df hg hx h⟩

#print axioms chart_exact
#print axioms full_of_section
end
end Chapter10.WeakJacobian.Paper.SquareChart
