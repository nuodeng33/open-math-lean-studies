import KSFullOuterChart

namespace KSOuter.Atlas
open KSSeed KSTorus Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section
variable {B : Type*} [Fintype B]

def change (i j x : Base B) : Lattice B := fun k => shift (i k) (j k) (x k)
def start (z : Ambient B) : Lattice B := fun k => offset (z k)
def domain (i j : Base B) := (chart i).source ∩ (chart j).source

theorem moving {x i j : Base B} (h : x ∈ domain i j) :
    embed (change i j x) = chart j x - chart i x :=
  funext fun k => KSSeed.trans ⟨source.mp h.1 k,source.mp h.2 k⟩

theorem first (z : Ambient B) : embed (start z) = chart (project z) (project z)-z :=
  funext fun k => offsetVal (z k)

theorem fixed (x : Base B) : start (chart x x) = 0 :=
  funext fun k => atLocal (x k)

theorem centralChange {x i : Base B} (h : x ∈ (chart i).source) :
    change i i x = 0 := funext fun k => KSSeed.self (source.mp h k)

theorem composed {x i j l : Base B} (h : x ∈ domain i j) (e : x ∈ (chart l).source) :
    change j l x + change i j x = change i l x :=
  funext fun k => KSSeed.composition ⟨source.mp h.1 k,source.mp h.2 k⟩ (source.mp e k)

theorem negative {x i j : Base B} (h : x ∈ domain i j) :
    change j i x = -change i j x :=
  funext fun k => KSSeed.flipShift ⟨source.mp h.1 k,source.mp h.2 k⟩

theorem constant {x i j : Base B} (h : x ∈ domain i j) :
    ∀ᶠ y in 𝓝 x, change i j y = change i j x := by
  simp only [funext_iff,change]
  apply Filter.eventually_all.mpr
  intro k
  exact (continuous_apply k).continuousAt.eventually
    (KSSeed.locallyConstant ⟨source.mp h.1 k,source.mp h.2 k⟩)

omit [Fintype B] in
theorem projectLattice (z : Ambient B) (a : Lattice B) :
    project (z+embed a) = project z := funext fun k => projectAdd (a k) (z k)

omit [Fintype B] in
theorem startAdd (z : Ambient B) (a : Lattice B) :
    start (z+embed a)+a = start z := funext fun k => offsetAdd (a k) (z k)

theorem inChart (p : Ambient B) :
    ∀ᶠ z in 𝓝 p, project z ∈ (chart (project p)).source :=
  projContinuous.continuousAt.eventually ((chart _).open_source.eventually_mem (central _))

theorem near (p : Ambient B) :
    ∀ᶠ z in 𝓝 p, chart (project p) (project z) = z+embed (start p) := by
  filter_upwards [affine (z:=p) (x:=project p) (central _)] with z h
  rw [first,h]
  abel

theorem startsNear (p : Ambient B) :
    ∀ᶠ z in 𝓝 p, change (project p) (project z) (project z) + start p = start z := by
  simp only [funext_iff,change,project,Pi.add_apply,start]
  apply Filter.eventually_all.mpr
  intro k
  exact (continuous_apply k).continuousAt.eventually (offsetNear (p k))

theorem chartAnalytic (i : Base B) {x : Base B} (h : x ∈ (chart i).source) :
    ContMDiffAt 𝓘(ℂ,Ambient B) 𝓘(ℂ,Ambient B) ω (chart i) x :=
  contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas i) h

end
end KSOuter.Atlas