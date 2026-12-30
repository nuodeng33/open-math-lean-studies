import KSFullAmbientSides

namespace KSAmbient
open Filter Topology
open scoped Matrix Manifold ContDiff
open scoped KSOuter.Atlas
noncomputable section

open KSSeed KSOuter KSTag KSTorus

def zone (j : Vertex) : Fin 6 := if kind j then 5 else 4

def scope (b : Bool) (k : Fin 6) (p : KSPatch.D) :=
  p ∈ KSPatch.firstSheet b k ∩ KSPatch.secondSheet b k

def restrictions (j : Vertex) (a c : Prop) : Prop :=
  ((selects (KSGrid.shape j)).1 = true → a) ∧
  ((selects (KSGrid.shape j)).2 = true → c)

def locus (j : Vertex) (z : KSGerm.V) :=
  restrictions j (z 2 = 0 ∧ z 3 = 0) (z 0 = 0 ∧ z 1 = 0)

theorem criterion (b : Bool) (s : Vertex) (x : KSPatch.D) :
    x ∈ Atlas.levelSet (vertex b s) ↔
    KSTag.test b (kind s) (KSGrid.shape s) (fun p => induce Z p = 0) x := by
  let y := Atlas.chart x x
  have a := (drawn b s (fun u => quotient (lambda u)=0) y).trans
    (lowerTest b (kind s) (KSGrid.shape s) y)
  rw [show Atlas.project y = x from Atlas.returns (Atlas.central _)] at a
  exact a

theorem atZone (b : Bool) (s : Vertex) (x : KSPatch.D) :
    x ∈ Atlas.levelSet (vertex b s) ↔ restrictions s
      (x ∈ KSPatch.firstSheet b (zone s)) (x ∈ KSPatch.secondSheet b (zone s)) := by
  fin_cases s <;>
    simp [KSPatch.firstSheet,KSPatch.secondSheet,zone,kind,
      KSLocal.Chart.crossing,KSPatch.single,criterion,restrictions,KSTag.test,selects,KSGrid.shape]

theorem occupied (b : Bool) (s : Vertex) (w : Position b s) (x : KSPatch.D)
    (h : x ∈ region b s w) :
    ∀ᶠ y in 𝓝 x, y ∈ region b s w ↔ y ∈ Atlas.levelSet (vertex b s) := by
  have u : region b s w ⊆ Atlas.levelSet (vertex b s) := by
    rw [setUnion];exact Set.subset_iUnion _ _
  have k : Atlas.project (Atlas.chart x x) ∈ region b s w := by
    rwa [Atlas.returns (Atlas.central _)]
  filter_upwards [Atlas.nearby (vertex b s) x (u h),
    (Atlas.chart x).open_source.mem_nhds (Atlas.central x)] with y a c
  refine ⟨fun t => u t,fun t => ?_⟩
  rw [←sameRegion b s w _ k]
  have m := (Atlas.supportIff _ _ _).mpr (a t)
  rw [asLeaf]
  exact ⟨_,m,Atlas.returns c⟩

theorem sectionTest (b : Bool) (s : Vertex) (w : Position b s) (x : KSPatch.D)
    (h : x ∈ region b s w) (k : scope b (zone s) x) :
    ∀ᶠ z in 𝓝 (0:KSGerm.V),
      KSPatch.sectionAt b (zone s) x z ∈ region b s w ↔ locus s z := by
  have d := KSPatch.normalForm b (zone s) x ((KSPatch.crossing _ _ _).mpr k)
  have m := (KSPatch.sectionAnalytic b (zone s) x).continuous.continuousAt (x:=0)
  rw [ContinuousAt,KSPatch.sectionCentre] at m
  filter_upwards [m.eventually (occupied _ _ _ _ h),d] with z u v
  rw [u,atZone,locus]
  exact and_congr (imp_congr Iff.rfl v.1) (imp_congr Iff.rfl v.2)

end
end KSAmbient