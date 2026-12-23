module

public import StructureCompetition.Angular.Products

/-! The stable core, the pointwise open locus and the robust locus commute with finite products. -/

@[expose] public section

namespace StructureCompetition.Angular
open Filter Topology Set
noncomputable section

open Real

variable {ι : Type*} {P X : ι → Type*}
variable [∀ i, TopologicalSpace (P i)] [∀ i, TopologicalSpace (X i)] [Finite ι]
variable {f : ∀ i, P i → X i} {A : ∀ i, Set (P i)} {p : ∀ i, P i}

theorem product_stable (f : ∀ i, P i → X i) :
    stableCore (Pi.map f)=univ.pi (fun i => stableCore (f i)) := by
  let S := stableCore (Pi.map f)
  have hh : S⊆glaeserStep (Pi.map f) S := (glaeserStep_stableCore _).symm.subset
  refine Set.Subset.antisymm ?_ ?_
  · intro p hp
    apply mem_univ_pi.mpr
    intro i
    have hv : Function.eval i '' S⊆glaeserStep (f i) (Function.eval i '' S) := by
      rintro _ ⟨q,hq,rfl⟩
      exact project_open (hh hq) i
    exact subset_stableCore_of_isOpenMap (f i)
      ((isOpenMap_restrictToTarget_iff_subset_glaeserStep _ _).mpr hv)
      (mem_image_of_mem (Function.eval i) hp)
  apply subset_stableCore_of_isOpenMap
  apply (isOpenMap_restrictToTarget_iff_subset_glaeserStep _ _).mpr
  intro p hp
  apply product_open
  intro i
  exact (show p i∈glaeserStep (f i) (stableCore (f i)) by
    rw [glaeserStep_stableCore];exact mem_univ_pi.mp hp i)

theorem product_locus (f : ∀ i, P i → X i) :
    openLocus (Pi.map f)=univ.pi (fun i => openLocus (f i)) := by
  ext p
  rw [←glaeserStep_univ,mem_univ_pi]
  constructor
  · intro h i
    have hv := project_open h i
    have he : Function.eval i '' (univ : Set (∀ i, P i))=univ := by
      rw [←pi_univ (α := P) univ,eval_image_univ_pi]
      exact univ_pi_nonempty_iff.mpr (fun j => ⟨p j,mem_univ _⟩)
    rw [he] at hv
    rw [←glaeserStep_univ]
    exact hv
  intro h
  have hv (i) : IsOpenAtOnInTarget (f i) univ (p i) :=
    (show p i∈glaeserStep (f i) univ by rw [glaeserStep_univ];exact h i)
  have he := product_open hv
  rw [pi_univ] at he
  exact he

theorem product_robust (f : ∀ i, P i → X i) :
    robustLocus (Pi.map f)=univ.pi (fun i => robustLocus (f i)) := by
  rw [robustLocus,product_locus,interior_pi_set finite_univ]
  rfl

end
end StructureCompetition.Angular
