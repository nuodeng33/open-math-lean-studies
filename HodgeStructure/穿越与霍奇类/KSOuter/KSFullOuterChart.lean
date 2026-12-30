import KSFullOuterPairs

namespace KSOuter.Atlas
open KSSeed KSTorus Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

abbrev Base (B : Type*) := B → Surface

variable {B : Type*} [Fintype B]

def chart (x : Base B) : OpenPartialHomeomorph (Base B) (Ambient B) :=
  OpenPartialHomeomorph.pi fun i => (P.chart (x i)).trans KSSeed.cover.toHomeomorph.toOpenPartialHomeomorph

def project (x : Ambient B) : Base B := fun i => quotient (x i)

theorem chartEq (x y : Base B) (i : B) : chart x y i = localZ (x i) (y i) := rfl

theorem source {x y : Base B} : y ∈ (chart x).source ↔ ∀ i, y i ∈ (P.chart (x i)).source := by
  constructor
  · intro h i
    exact (h i trivial).1
  exact fun h i _ => ⟨h i,trivial⟩

theorem central (x : Base B) : x ∈ (chart x).source := source.mpr fun _ => P.source _

theorem inverse (x : Base B) : (⇑(chart x).symm) = project := by
  funext z i
  change (P.chart (x i)).symm (KSSeed.cover.symm (z i)) = _
  rw [P.chartInverse]
  rfl

theorem returns {x y : Base B} (h : y ∈ (chart x).source) : project (chart x y) = y := by
  rw [←inverse x]
  exact (chart x).left_inv h

omit [Fintype B] in
theorem projContinuous : Continuous (project (B:=B)) :=
  continuous_pi fun _ => analyticQuotient.continuous.comp (continuous_apply _)

theorem single {z : Pair} {x : Surface} (h : quotient z ∈ (P.chart x).source) :
    ∀ᶠ w in 𝓝 z, localZ x (quotient w) = localZ x (quotient z) + (w-z) := by
  have k : P.exp (KSSeed.cover.symm z) ∈ (P.chart x).source := h
  filter_upwards [KSSeed.cover.symm.continuous.continuousAt.eventually (P.transition k)] with w t
  change P.chart x (quotient w) = P.chart x (quotient z) +
      (KSSeed.cover.symm w-KSSeed.cover.symm z) at t
  rw [localZ,localZ,t,map_add,map_sub,KSSeed.cover.apply_symm_apply,KSSeed.cover.apply_symm_apply]

theorem affine {z : Ambient B} {x : Base B} (h : project z ∈ (chart x).source) :
    ∀ᶠ w in 𝓝 z, chart x (project w) = chart x (project z) + (w-z) := by
  simp only [funext_iff,Pi.add_apply,Pi.sub_apply,chartEq,project]
  apply Filter.eventually_all.mpr
  intro i
  exact (continuous_apply i).continuousAt.eventually (single (source.mp h i))

scoped instance atlas : ChartedSpace (Ambient B) (Base B) where
  atlas := Set.range chart
  chartAt := chart
  mem_chart_source := central
  chart_mem_atlas x := ⟨x,rfl⟩

scoped instance manifold : IsManifold 𝓘(ℂ,Ambient B) ω (Base B) := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ z hz
  apply ContDiffAt.contDiffWithinAt
  have a : (chart x).symm z ∈ (chart y).source := hz.1.2
  rw [inverse] at a
  have c : ContDiffAt ℂ ω (fun w => chart y (project z) + (w-z)) z := by fun_prop
  change ContDiffAt ℂ ω (fun w : Ambient B => chart y ((chart x).symm w)) z
  rw [inverse]
  exact c.congr_of_eventuallyEq (affine a)

theorem projectAnalytic :
    ContMDiff 𝓘(ℂ,Ambient B) 𝓘(ℂ,Ambient B) ω (project (B:=B)) := by
  intro z
  apply contMDiffAt_iff.mpr
  refine ⟨projContinuous.continuousAt,?_⟩
  apply ContDiffAt.contDiffWithinAt
  have p := affine (z:=z) (x:=project z) (central _)
  have c : ContDiffAt ℂ ω (fun w => chart (project z) (project z)+(w-z)) z := by fun_prop
  exact c.congr_of_eventuallyEq p

end
end KSOuter.Atlas