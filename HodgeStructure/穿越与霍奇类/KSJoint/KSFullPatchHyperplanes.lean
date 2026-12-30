import KSFullPatchAtlas

namespace KSPatch
open KSSeed KSOuter Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

def single (i : Four) : Vertex := ![2,3,4,5] i

def cuts : Rows := !![0,1,0,1;0,-1,1,0;1,0,0,-1;1,0,-1,0]

theorem last (b : Bool) (j : Four) :
    (vertex b (single j)).chart.rows 3 = (cuts*forward b) j := by
  cases b <;> fin_cases j <;> decide +kernel

theorem constrained (b : Bool) (j i : Four) :
    (vertex b (single j)).free i = false ↔ i=3 := by
  cases b <;> fin_cases j <;> fin_cases i <;> decide +kernel

theorem liftNormal (i : Four) (x : W) :
    (tuple (lambda ∘ x)).h i = lambda (applyRows cuts x i) := by
  have opp (p : Pair) : lambda (-p) = -lambda p := by
    apply Prod.ext <;> simp [lambda]
  rw [KSOuter.read]
  fin_cases i <;>
    simp [tuple,KSLocal.Chart.h,cuts,Fin.sum_univ_four,Atlas.lambdaAdd,opp,sub_eq_add_neg,
      add_comm]

theorem quotientNormal (i : Four) (x : W) :
    (tuple (Atlas.project x)).h i = quotient ((tuple x).h i) := by
  fin_cases i <;> simp [tuple,KSLocal.Chart.h,Atlas.project]

theorem transformed (b : Bool) (i : Four) (x : W) :
    (tuple (transform b x)).h i =
      lambda (applyRows (vertex b (single i)).chart.rows x 3) := by
  change (tuple (lambda ∘ applyRows (forward b) x)).h i = _
  rw [liftNormal,rowsMultiply]
  change lambda (line ((cuts*forward b) i) x) =
     lambda (line ((vertex b (single i)).chart.rows 3) x)
  rw [last]

def onBase (b : Bool) (p : D) := Atlas.project (transform b (centre p))

theorem descends (b : Bool) (x : W) : onBase b (Atlas.project x) =
    Atlas.project (transform b x) := by
  rw [onBase,centre,transformChart,Atlas.projectLattice]

theorem criterion (b : Bool) (i : Four) (x : D) :
    x ∈ Atlas.levelSet (vertex b (single i)) ↔ (tuple (onBase b x)).h i = 0 := by
  change Atlas.levelAt _ (centre x) ↔ _
  rw [onBase,quotientNormal,transformed,Atlas.levelAt]
  simp only [constrained,forall_eq]

theorem crossing (b : Bool) (k : Fin 6) (x : D) :
    (tuple (onBase b x)).meets k ↔
      x ∈ Atlas.levelSet (vertex b (single (KSLocal.Chart.crossing k).1)) ∧
      x ∈ Atlas.levelSet (vertex b (single (KSLocal.Chart.crossing k).2)) := by
  rw [criterion,criterion]
  rfl

end
end KSPatch