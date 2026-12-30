import ProfilesAlong

open Set StructureCompetition
open scoped Classical Topology
noncomputable section
namespace Profiles

variable {U I : Type} [TopologicalSpace U] [Fintype I]
variable {S : U → Set I} {u : U} {z : I → ℝ}

theorem stays (g : full S u) (nz : ∀ i, 0 ≤ z i)
    (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
    out S (point S u z t) ∈ span S (island g) := by
  let b : Ioc (0 : ℝ) 1 := ⟨1,zero_lt_one,le_rfl⟩
  have c : track g nz b = ⟨_,at_one g⟩ := Subtype.ext (one_point S u z)
  have : PreconnectedSpace (Ioc (0:ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioc
  have e : track g nz ⟨t,ht⟩ ∈ connectedComponent (track g nz b) :=
    (isPreconnected_range (track_cont g nz)).subset_connectedComponent
      (mem_range_self b) (mem_range_self _)
  rw [c] at e
  exact ⟨_,⟨track g nz ⟨t,ht⟩,ConnectedComponents.coe_eq_coe'.mpr e,rfl⟩,rfl⟩

theorem limits (g : full S u) (h : legal (S u) z) (nz : ∀ i, 0 ≤ z i) :
    z ∈ closure (span S (island g)) := by
  have e : (0:ℝ) ∈ closure (Ioc (0:ℝ) 1) := by
    rw [closure_Ioc zero_ne_one]
    exact ⟨le_rfl,zero_le_one⟩
  have d := mem_closure_image ((out_cont S).comp (point_cont S u z)).continuousAt e
  rw [Function.comp_apply,zero_point h] at d
  apply closure_mono _ d
  rintro _ ⟨t,ht,rfl⟩
  exact stays g nz t ht

end Profiles
