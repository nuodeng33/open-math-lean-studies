module

public import ProjectiveSections.Coordinates

@[expose] public section
namespace MultiplicationBudget.ProjectiveSections
open CutRanks Variations Specialization Submodule
noncomputable section

open Module

variable {K X Y Z : Type} [Field K] [AddCommGroup X] [Module K X]
  [AddCommGroup Y] [Module K Y] [AddCommGroup Z] [Module K Z]

lemma image_le (S : Submodule K X) (f : X →ₗ[K] Y) (g : X →ₗ[K] Z)
    [FiniteDimensional K (S.map f)] (h : ∀ x ∈ S, f x = 0 → g x = 0) :
    finrank K ↥(S.map g) ≤ finrank K ↥(S.map f) := by
  have inc : (f.domRestrict S).ker ≤ (g.domRestrict S).ker :=
    fun x hx => h x.val x.property hx
  have : FiniteDimensional K (f.domRestrict S).range := by
    rw [LinearMap.range_domRestrict]
    infer_instance
  have := (f.domRestrict S).quotKerEquivRange.symm.finiteDimensional
  rw [←LinearMap.range_domRestrict,←LinearMap.range_domRestrict,
    ←(g.domRestrict S).quotKerEquivRange.finrank_eq,←(f.domRestrict S).quotKerEquivRange.finrank_eq]
  exact codim_mono inc

lemma image_pair (S : Submodule K X) (f : X →ₗ[K] Y) (g : X →ₗ[K] Z)
    [FiniteDimensional K (S.map f)] [FiniteDimensional K ((S ⊓ f.ker).map g)] :
    finrank K ↥(S.map (f.prod g)) = finrank K ↥(S.map f)+finrank K ↥((S ⊓ f.ker).map g) := by
  let x := f.domRestrict S
  let y := g.domRestrict S
  have eq : x.ker.map y = (S ⊓ f.ker).map g := by
    ext z
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨u.val,⟨u.property,hu⟩,rfl⟩
    rintro ⟨u,⟨hu,hf⟩,rfl⟩
    exact ⟨⟨u,hu⟩,hf,rfl⟩
  have : FiniteDimensional K x.range := by
    rw [show x = f.domRestrict S from rfl,LinearMap.range_domRestrict]
    infer_instance
  have := x.quotKerEquivRange.symm.finiteDimensional
  have : FiniteDimensional K (x.ker.map y) := by rw [eq]; infer_instance
  obtain ⟨_,he⟩ := jump x.ker y _ rfl
  rw [←LinearMap.ker_prod,(x.prod y).quotKerEquivRange.finrank_eq,
    x.quotKerEquivRange.finrank_eq,eq] at he
  rw [←LinearMap.range_domRestrict S (f.prod g),←LinearMap.range_domRestrict S f]
  exact he

end
end MultiplicationBudget.ProjectiveSections
