module

public import AIndexGeometry.LocalSum
public import AIndexGeometry.Outer

@[expose] public section
namespace MultiplicationBudget.AIndexGeometry
open unitInterval Set Finset
open scoped BigOperators
open MultiplicationBudget.AIndexGrid MultiplicationBudget.AEndWinding
noncomputable section
local instance : Fact (0 < (2*Real.pi : ℝ)) := ⟨by positivity⟩

theorem cylinder_index_sum (F : ℝ × ℝ → ℂ) (a b θ : ℝ) (hab : a<b)
    (Z : Finset (ℝ × ℝ))
    (hZ : ∀ q∈Z, a<q.1 ∧ q.1<b ∧ θ<q.2 ∧ q.2<θ+2*Real.pi)
    (hF : ContinuousOn F (box a b θ (θ+2*Real.pi)))
    (hz : ∀ q∈box a b θ (θ+2*Real.pi), F q=0 ↔ q∈Z)
    (seam : ∀ x ∈ Icc a b, F (x,θ+2*Real.pi)=F (x,θ))
    (K : ℝ × ℝ → ℤ) (hloc : ∀ q∈Z, hasLocalIndex F q (K q)) :
    ∃ (outer : Path (phase (F (b,θ))) (phase (F (b,θ))))
      (inner : Path (phase (F (a,θ))) (phase (F (a,θ)))),
      (∀ u, outer u=phase (F (b,θ+2*Real.pi*(u:ℝ)))) ∧
      (∀ u, inner u=phase (F (a,θ+2*Real.pi*(u:ℝ)))) ∧
      loopWinding outer - loopWinding inner = ∑ q∈Z, K q := by
  have hθ : θ<θ+2*Real.pi := by linarith [Real.pi_pos]
  obtain ⟨G⟩ := zeroGrid_exists Z a b θ (θ+2*Real.pi) hab hθ hZ
  let P := G.planeData F hF hz
  have hs := G.degree_sum F hF hz K hloc
  have hneL (y : ℝ) (hy : y∈Icc θ (θ+2*Real.pi)) : (a,y)∈P.D ∧ P.field (a,y)≠0 := by
    have hp : (a,y)∈box a b θ (θ+2*Real.pi) := ⟨le_rfl,hab.le,hy.1,hy.2⟩
    refine ⟨hp,?_⟩
    intro he
    have hq := hZ _ ((hz _ hp).mp he)
    exact lt_irrefl _ hq.1
  have hneR (y : ℝ) (hy : y∈Icc θ (θ+2*Real.pi)) : (b,y)∈P.D ∧ P.field (b,y)≠0 := by
    have hp : (b,y)∈box a b θ (θ+2*Real.pi) := ⟨hab.le,le_rfl,hy.1,hy.2⟩
    refine ⟨hp,?_⟩
    intro he
    have hq := hZ _ ((hz _ hp).mp he)
    exact lt_irrefl _ hq.2.1
  have hcontL : ContinuousOn (fun y => P.direction (a,y)) (Icc θ (θ+2*Real.pi)) :=
    P.direction_cont.comp (by fun_prop) hneL
  have hcontR : ContinuousOn (fun y => P.direction (b,y)) (Icc θ (θ+2*Real.pi)) :=
    P.direction_cont.comp (by fun_prop) hneR
  let δL := intervalPath (fun y => P.direction (a,y)) hθ.le hcontL
  let δR := intervalPath (fun y => P.direction (b,y)) hθ.le hcontR
  have hperL : P.direction (a,θ+2*Real.pi)=P.direction (a,θ) := congrArg phase (seam a ⟨le_rfl,hab.le⟩)
  have hperR : P.direction (b,θ+2*Real.pi)=P.direction (b,θ) := congrArg phase (seam b ⟨hab.le,le_rfl⟩)
  let outer : Path (phase (F (b,θ))) (phase (F (b,θ))) := ⟨δR.toContinuousMap,δR.source,δR.target.trans hperR⟩
  let inner : Path (phase (F (a,θ))) (phase (F (a,θ))) := ⟨δL.toContinuousMap,δL.source,δL.target.trans hperL⟩
  have hleft : increment (P.edges.verticalColumn 0 G.n) = increment δL := by
    let f (y : ℝ) := P.direction (G.X 0,y)
    have hc : ContinuousOn f (Icc (G.Y 0) (G.Y G.n)) := by
      rw [G.y0,G.yn]
      simpa [f,G.x0] using hcontL
    have he := chain_interval f G.Y G.monoY (P.edges.vertical 0) (fun _ _ => rfl) G.n hc
    refine he.trans (increment_congr _ _ ?_)
    intro u
    change P.direction (G.X 0,linear (G.Y 0) (G.Y G.n) u) = P.direction (a,linear θ (θ+2*Real.pi) u)
    rw [G.x0,G.y0,G.yn]
  have hright : increment (P.edges.verticalColumn G.m G.n) = increment δR := by
    let f (y : ℝ) := P.direction (G.X G.m,y)
    have hc : ContinuousOn f (Icc (G.Y 0) (G.Y G.n)) := by
      rw [G.y0,G.yn]
      simpa [f,G.xm] using hcontR
    have he := chain_interval f G.Y G.monoY (P.edges.vertical G.m) (fun _ _ => rfl) G.n hc
    refine he.trans (increment_congr _ _ ?_)
    intro u
    change P.direction (G.X G.m,linear (G.Y 0) (G.Y G.n) u) = P.direction (b,linear θ (θ+2*Real.pi) u)
    rw [G.xm,G.y0,G.yn]
  have hseam : increment (P.edges.horizontalRow G.n G.m) = increment (P.edges.horizontalRow 0 G.m) := by
    simp only [EdgeGrid.horizontalRow,chain_increment]
    apply Finset.sum_congr rfl
    intro i hi
    apply increment_congr
    intro u
    change phase (F (linear (G.X i) (G.X (i+1)) u,G.Y G.n)) = phase (F (linear (G.X i) (G.X (i+1)) u,G.Y 0))
    rw [G.yn,G.y0,seam _ (linear_bounds (G.xbound i) (G.xbound (i+1)) u)]
  have hwR : increment δR = (loopWinding outer : ℝ) := by
    rw [← loop_increment]
    exact increment_congr _ _ (fun _ => rfl)
  have hwL : increment δL = (loopWinding inner : ℝ) := by
    rw [← loop_increment]
    exact increment_congr _ _ (fun _ => rfl)
  refine ⟨outer,inner,?_,?_,?_⟩
  · intro u
    change phase (F (b,linear θ (θ+2*Real.pi) u)) = phase (F (b,θ+2*Real.pi*(u:ℝ)))
    congr 3
    unfold linear; ring
  · intro u
    change phase (F (a,linear θ (θ+2*Real.pi) u)) = phase (F (a,θ+2*Real.pi*(u:ℝ)))
    congr 3
    unfold linear; ring
  · have hw : increment (P.edges.outerLoop G.m G.n) = (loopWinding outer:ℝ)-(loopWinding inner:ℝ) := by
      simp only [EdgeGrid.outerLoop,increment_trans,increment_symm,hseam,hleft,hright,hwR,hwL]
      ring
    rw [loop_increment] at hw
    have hw' : loopWinding (P.edges.outerLoop G.m G.n) = loopWinding outer-loopWinding inner := by exact_mod_cast hw
    exact hw'.symm.trans hs
end
end MultiplicationBudget.AIndexGeometry
