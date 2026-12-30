import HaloBasis
namespace Sections
open Module Submodule
noncomputable section
variable {k : Type*} [Field k] {A : Type*} [CommRing A] [Algebra k A]
namespace Mirror

variable (z : Aug k A) (P : Ideal A)

theorem reduced_sum {ι : Type} [Fintype ι] (x : ι → A) (hx : ∀ i, x i ∈ P) (v : ι → A) :
    erase z P (table x v) = ∑ i, (z.res (v i)) • erase z P (x i) := by
  simp only [table,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply,
    smul_eq_mul,map_sum,on_column z P _ _ (hx _)]

variable [FiniteDimensional k A]

theorem tight :
    ∃ x : Fin (finrank k (columns z P)) → A,
    LocalArity.pin (LinearMap.ker (table x)) (nils z) := by
  let e := finBasis k (columns z P)
  choose x hx he using fun i => (show ∃ a ∈ P, erase z P a = (e i).val from (e i).property)
  refine ⟨x,?_⟩
  intro v hv i
  have h : (∑ j, z.res (v j) • e j) = 0 := by
    apply Subtype.ext
    change (columns z P).subtype (∑ j, z.res (v j) • e j) = 0
    rw [map_sum]
    simp only [map_smul,Submodule.subtype_apply,←he]
    rw [←reduced_sum z P x hx v,show table x v = 0 from hv,map_zero]
  exact (central_zero z _).mpr
    ((Fintype.linearIndependent_iff.mp e.linearIndependent) _ h i)

theorem force (r : ℕ) (hw : LocalArity.width A A r) :
    need k (nils z) P ≤ r := by
  obtain ⟨x,hp⟩ := tight z P
  have h := hw _ (table x) _ (only_max z) hp
  rwa [Fintype.card_fin,height] at h

end Mirror
end
end Sections
