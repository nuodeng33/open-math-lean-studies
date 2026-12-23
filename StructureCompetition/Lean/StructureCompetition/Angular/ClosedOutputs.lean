module

public import StructureCompetition.Angular.OneMenu

/-! Positive dilation preserves each stable component, and nonnegative dilation preserves its closed output. -/

@[expose] public section

namespace StructureCompetition.Angular
open Filter Topology Set
noncomputable section

open Real

variable {P F : Type*} [TopologicalSpace P]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {d : ℕ} {C : Cone P} {f : P → F} {x : P} {y : F} {t : ℝ}

variable {c : ConnectedComponents (stableCore f)}

theorem Homogeneous.component_scale (h : Homogeneous C d f) (ht : 0<t)
    (hx : x∈stableComponentSet f c) : C.radius t x∈stableComponentSet f c := by
  let r := fun s => C.radius s x
  have hc : Continuous r := C.continuous.comp (continuous_id.prodMk continuous_const)
  have hs : r '' Ioi 0⊆stableCore f := by
    rintro _ ⟨s,hs,rfl⟩
    exact h.stable_scale hs (stableComponentSet_subset_stableCore _ _ hx)
  obtain ⟨u,hu,_⟩ := connected_subset_stableCore_subset_component f
    (isConnected_Ioi.image _ hc.continuousOn) hs
  have he : u=c := by
    by_contra hn
    exact Set.disjoint_left.mp (stableComponentSet_disjoint_of_ne f hn)
      (hu ⟨1,zero_lt_one,C.one _⟩) hx
  subst u
  exact hu ⟨t,ht,rfl⟩

theorem Homogeneous.open_output (h : Homogeneous C d f) (ht : 0<t)
    (hy : y∈f '' stableComponentSet f c) : t • y∈f '' stableComponentSet f c := by
  obtain ⟨x,hx,rfl⟩ := hy
  refine ⟨_,h.component_scale (show 0<t^((d:ℝ)⁻¹) by positivity) hx,?_⟩
  rw [h.scale _ (by positivity),Real.rpow_inv_natCast_pow ht.le h.degree.ne']

def Conical (A : Set F) := ∀ t : ℝ, 0≤t → ∀ x∈A, t • x∈A

theorem Homogeneous.closed_output (h : Homogeneous C d f) (c : ConnectedComponents (stableCore f)) :
    Conical (closure (f '' stableComponentSet f c)) := by
  intro t ht y hy
  have he : t∈closure (Ioi (0:ℝ)) := by rwa [closure_Ioi,mem_Ici]
  apply map_mem_closure (f := fun p : ℝ × F => p.1 • p.2) continuous_smul
    (show (t,y)∈closure (Ioi (0:ℝ) ×ˢ (f '' stableComponentSet f c)) by
      rw [closure_prod_eq];exact ⟨he,hy⟩)
  exact fun _ hp => h.open_output hp.1 hp.2

theorem Conical.zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : Set F} (h : Conical A) (hne : A.Nonempty) : (0:F)∈A := by
  obtain ⟨x,hx⟩ := hne
  simpa only [zero_smul] using h 0 le_rfl x hx

end
end StructureCompetition.Angular
