import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.Basis.Defs

namespace KSFinal
namespace Anchor

open scoped TensorProduct

variable {K U V : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V]
variable {ι : Type*}
variable {F : ℕ → Submodule K U} {G : ℕ → Submodule K V} {c i : ℕ}
    {W : Submodule K (U ⊗[K] V)}

noncomputable def slant (φ : U →ₗ[K] K) : (U ⊗[K] V) →ₗ[K] V :=
  (TensorProduct.lid K V).toLinearMap.comp (TensorProduct.map φ LinearMap.id)

@[simp] theorem slant_pure (φ : U →ₗ[K] K) (u : U) (v : V) :
    slant φ (u ⊗ₜ[K] v) = φ u • v := by
  simp [slant]

def tensorLevel (F : ℕ → Submodule K U) (G : ℕ → Submodule K V) (c : ℕ) :
    Submodule K (U ⊗[K] V) :=
  Submodule.span K {w | ∃ (i : ℕ) (u : U) (v : V),
                                  u ∈ F i ∧ v ∈ G (c-i) ∧ w = u ⊗ₜ[K] v}

lemma tensorLevel.pure {u : U} {v : V} (hu : u ∈ F i) (hv : v ∈ G (c-i)) :
    u ⊗ₜ[K] v ∈ tensorLevel F G c :=
  Submodule.subset_span ⟨i,u,v,hu,hv,rfl⟩

def probes (A : Submodule K U) (W : Submodule K (U ⊗[K] V)) : Submodule K V :=
  Submodule.span K {v | ∃ (φ : U →ₗ[K] K), (∀ u ∈ A, φ u = 0) ∧
                               ∃ w ∈ W, v = slant φ w}

lemma probes.read {A : Submodule K U} {φ : U →ₗ[K] K}
    (hφ : ∀ u ∈ A, φ u = 0) {w : U ⊗[K] V} (hw : w ∈ W) :
    slant φ w ∈ probes A W :=
  Submodule.subset_span ⟨φ,hφ,w,hw,rfl⟩

lemma probes.mono {W' : Submodule K (U ⊗[K] V)} (h : W ≤ W') (A : Submodule K U) :
    probes A W ≤ probes A W' := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨φ,hφ,w,hw,rfl⟩
  exact probes.read hφ (h hw)

end Anchor
end KSFinal
