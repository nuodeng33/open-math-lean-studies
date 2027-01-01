import QuadricSplitProjectors
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms

noncomputable section

open TensorProduct

namespace QuadricSplit

variable {k A B C D V W Z : Type*} [Field k]
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [AddCommGroup D] [AddCommGroup V] [AddCommGroup W] [AddCommGroup Z]
  [Module k A] [Module k B] [Module k C] [Module k D]
  [Module k V] [Module k W] [Module k Z]

theorem descend (f : A →ₗ[k] B) (g : A →ₗ[k] Z)
    (h : ∀ x, f x = 0 → g x = 0) :
    ∃ r : B →ₗ[k] Z, ∀ x, r (f x) = g x := by
  have hh : f.ker ≤ g.ker := fun x hx => h x hx
  obtain ⟨r,hr⟩ := LinearMap.exists_extend
    ((f.ker.liftQ g hh).comp f.quotKerEquivRange.symm.toLinearMap)
  refine ⟨r,?_⟩
  intro x
  have a := DFunLike.congr_fun hr (⟨f x,x,rfl⟩ : f.range)
  change r (f x) = (f.ker.liftQ g hh)
    (f.quotKerEquivRange.symm ⟨f x,x,rfl⟩) at a
  exact a.trans (congrArg (f.ker.liftQ g hh)
    (f.quotKerEquivRange_symm_apply_image x (show f x ∈ f.range from ⟨x,rfl⟩)))



theorem coefficient_extension (i : A →ₗ[k] B) (δ : C →ₗ[k] B) (l : A →ₗ[k] k)
    (h : ∀ x, i x ∈ δ.range → l x = 0) :
    ∃ L : B →ₗ[k] k, (∀ x, L (i x) = l x) ∧ ∀ y, L (δ y) = 0 := by
  let f := i.comp (LinearMap.fst k A C) - δ.comp (LinearMap.snd k A C)
  let g := l.comp (LinearMap.fst k A C)
  have hh : ∀ x, f x = 0 → g x = 0 := by
    rintro ⟨a,c⟩ he
    exact h a ⟨c,(sub_eq_zero.mp he).symm⟩
  obtain ⟨L,hL⟩ := descend f g hh
  refine ⟨L,?_,?_⟩
  · intro x
    simpa [f,g] using hL (x,0)
  · intro y
    simpa [f,g] using hL (0,y)

end QuadricSplit
