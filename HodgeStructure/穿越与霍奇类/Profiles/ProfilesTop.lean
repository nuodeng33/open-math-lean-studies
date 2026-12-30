import ProfilesSpace
import Mathlib.Order.Preorder.Finite

open Set StructureCompetition
open scoped Classical Topology
noncomputable section
namespace Profiles

variable {U I : Type} [TopologicalSpace U] [Fintype I]
variable {S : U → Set I} {u : U} {z : I → ℝ}

omit [TopologicalSpace U] in
theorem larger (S : U → Set I) (u : U) : ∃ v, S u ⊆ S v ∧ full S v := by
  obtain ⟨v,hv,h⟩ := Set.Finite.exists_maximalFor' S {w | S u ⊆ S w}
    (Set.toFinite _) ⟨u,Subset.rfl⟩
  exact ⟨v,hv,fun w hw => h (Set.Subset.trans hv hw) hw⟩

theorem live_open (A : Set I) : IsOpen {z : I → ℝ | live A z} := by
  rw [show {z : I → ℝ | live A z} = ⋂ i ∈ A, {z : I → ℝ | z i ≠ 0} by
    ext; simp [live]]
  exact (Set.toFinite A).isOpen_biInter (fun i _ => isOpen_ne_fun (continuous_apply i) continuous_const)

omit [TopologicalSpace U] in
theorem active (g : full S u) (lv : live (S u) z)
    (hz : z ∈ closure (range (out S))) : legal (S u) z := by
  intro i hi
  by_contra ne
  have l : live (insert i (S u)) z := by
    intro x hx
    exact (mem_insert_iff.mp hx).elim (fun e => e.symm ▸ ne) (lv x)
  obtain ⟨y,k,w,eq⟩ := mem_closure_iff.mp hz _ (live_open _) l
  subst y
  have hh : insert i (S u) ⊆ S (state w) := by
    intro r hr
    by_contra n
    exact k r hr (w.property r n)
  exact hi (g _ (Subset.trans (subset_insert _ _) hh) (hh (mem_insert _ _)))

end Profiles
