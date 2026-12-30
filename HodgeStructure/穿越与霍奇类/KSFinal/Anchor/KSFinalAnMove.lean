import KSFinalAnTest

namespace KSFinal
namespace Anchor

open Finset
open scoped TensorProduct

variable {K U V : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V]
variable {ι : Type*}
variable {F : ℕ → Submodule K U} {G : ℕ → Submodule K V} {c i : ℕ}
    {W : Submodule K (U ⊗[K] V)}

variable {V' : Type*} [AddCommGroup V'] [Module K V']

lemma slant_transport (m : V →ₗ[K] V') (φ : U →ₗ[K] K) (w : U ⊗[K] V) :
    m (slant φ w) = slant φ (TensorProduct.map LinearMap.id m w) := by
  induction w using TensorProduct.inductionOn with
  | tmul u v => simp
  | add x y ix iy => simp [map_add,ix,iy]

lemma transported_read (m : V →ₗ[K] V') (A : Submodule K U) :
    Submodule.map m (probes A W) =
      probes A (Submodule.map (TensorProduct.map LinearMap.id m) W) := by
  apply le_antisymm
  · refine Submodule.map_le_iff_le_comap.mpr (Submodule.span_le.mpr ?_)
    rintro _ ⟨φ,hφ,w,hw,rfl⟩
    change m (slant φ w) ∈ probes A _
    rw [slant_transport]
    exact probes.read hφ ⟨w,hw,rfl⟩
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨φ,hφ,_,⟨w,hw,rfl⟩,rfl⟩
    exact ⟨slant φ w, probes.read hφ hw, slant_transport _ _ _⟩

/-- Keeping a whole family of probes together is sufficient. No
individual vector need stay in the same Hodge bidegree. -/
theorem transfer [Fintype ι] {b : Module.Basis ι K U} {d : ι → ℕ}
    {G' : ℕ → Submodule K V'}
    (hs : Splits F b d) (hF : Antitone F) (hG' : Antitone G')
    (m : V →ₗ[K] V')
    (hbound : Submodule.map (TensorProduct.map LinearMap.id m) W ≤ tensorLevel F G' c)
    (hsub : ∀ i, Submodule.map m (probes (F (i+1)) W) ≤ G' (c-i) →
                     probes (F (i+1)) W ≤ G (c-i)) :
    W ≤ tensorLevel F G c := by
  apply probes_recover hs
  intro i
  apply hsub i
  rw [transported_read]
  exact (probes_iff hs hF hG').mp hbound i

end Anchor
end KSFinal
