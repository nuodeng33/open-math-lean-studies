import PeriodLabel
import Mathlib.Topology.Connected.PathConnected

/-! A tail of moving graphs meets every open patch. -/

namespace SweepPath
open Set Filter Topology
variable {J Y : Type*} [TopologicalSpace Y]

def sheet (a : J → unitInterval → Y) (j : J) : Set (unitInterval × Y) :=
  range fun t => (t,a j t)

def actual (a : J → unitInterval → Y) : Set (unitInterval × Y) :=
  {x | ∃ j, x.2 = a j x.1}

def Sweeps (a : J → unitInterval → Y) : Prop :=
  ∀ U : Set (unitInterval × Y), IsOpen U → U.Nonempty →
    ∀ᶠ j in cofinite, (sheet a j ∩ U).Nonempty

omit [TopologicalSpace Y] in
theorem within (a : J → unitInterval → Y) (j : J) : sheet a j ⊆ actual a := by
  rintro _ ⟨t,rfl⟩
  exact ⟨j,rfl⟩

theorem path_sheet (a : J → unitInterval → Y) (ha : ∀ j, Continuous (a j)) (j : J) :
    IsPathConnected (sheet a j) := by
  let f : ℝ → unitInterval := projIcc 0 1 zero_le_one
  have surj : Function.Surjective f := fun t => ⟨t,projIcc_of_mem zero_le_one t.property⟩
  let _ : PathConnectedSpace unitInterval := surj.pathConnectedSpace continuous_projIcc
  exact isPathConnected_range (continuous_id.prodMk (ha j))

theorem both [Infinite J] (a : J → unitInterval → Y) (h : Sweeps a)
    {U W : Set (unitInterval × Y)} (hu : IsOpen U) (hw : IsOpen W)
    (nu : U.Nonempty) (nw : W.Nonempty) :
    ∃ j, (sheet a j ∩ U).Nonempty ∧ (sheet a j ∩ W).Nonempty :=
  ((h U hu nu).and (h W hw nw)).exists

theorem dense_graph [Infinite J] (a : J → unitInterval → Y) (h : Sweeps a) :
    Dense (actual a) := by
  apply dense_iff_inter_open.mpr
  intro U ho hn
  obtain ⟨j,x,hx,hU⟩ := (h U ho hn).exists
  exact ⟨x,hU,within a j hx⟩

theorem connected_graph [Infinite J] (a : J → unitInterval → Y)
    (ha : ∀ j, Continuous (a j)) (h : Sweeps a) : IsConnected (actual a) := by
  obtain ⟨i⟩ := (inferInstance : Nonempty J)
  refine ⟨⟨(0,a i 0),i,rfl⟩,?_⟩
  rintro U W hu hw cov ⟨x,_,hx⟩ ⟨y,_,hy⟩
  obtain ⟨j,hj,hk⟩ := both a h hu hw ⟨x,hx⟩ ⟨y,hy⟩
  have hp : IsPreconnected (sheet a j) :=
    isPreconnected_range (continuous_id.prodMk (ha j))
  obtain ⟨z,hz,huv⟩ := hp U W hu hw ((within a j).trans cov) hj hk
  exact ⟨z,within a j hz,huv⟩

theorem subfamily {I : Type*} (a : J → unitInterval → Y)
    (h : Sweeps a) (e : I → J) (he : Function.Injective e) : Sweeps (a ∘ e) := by
  intro U hu hn
  exact (he.tendsto_cofinite.eventually (h U hu hn))

end SweepPath
