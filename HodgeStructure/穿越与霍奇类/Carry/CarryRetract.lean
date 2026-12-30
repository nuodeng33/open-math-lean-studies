import CarrySplit

namespace Sections
open LinearMap Module Submodule
noncomputable section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem sections (a : Submodule K V) (b : Submodule K (Dual K V)) :
    ∃ f : pairImage a b →ₗ[K] V, ∃ g : Dual K (pairImage a b) →ₗ[K] Dual K V,
    (∀ x, f x ∈ a) ∧ (∀ y, g y ∈ b) ∧ ∀ x y, g y (f x) = y x := by
  obtain ⟨f,hf,he⟩ := first_section a b
  have hx : ∀ x, f x ∈ b.dualCoannihilator → x=0 := by
    intro x h
    apply Subtype.ext
    rw [←he]
    exact (Submodule.Quotient.mk_eq_zero _).mpr h
  obtain ⟨s,hs⟩ := (f.dualMap.comp b.subtype).exists_rightInverse_of_surjective (dual_full b f hx)
  refine ⟨f,b.subtype.comp s,hf,fun y => (s y).property,?_⟩
  intro x y
  exact LinearMap.congr_fun (LinearMap.congr_fun hs y) x

theorem realize (a : Submodule K V) (b : Submodule K (Dual K V)) :
    let q := finrank K (pairImage a b)
    ∃ f : Fin q → V, ∃ g : Fin q → Dual K V,
    (∀ i, f i ∈ a) ∧ (∀ j, g j ∈ b) ∧ ∀ i j, g j (f i) = if i=j then 1 else 0 := by
  intro q
  let e := finBasis K (pairImage a b)
  obtain ⟨f,g,hf,hg,he⟩ := sections a b
  refine ⟨fun i => f (e i),fun j => g (e.coord j), fun i => hf _,fun j => hg _,?_⟩
  intro i j
  simp [he,e,Module.Basis.coord_apply,Finsupp.single_apply,eq_comm]

end
end Sections
