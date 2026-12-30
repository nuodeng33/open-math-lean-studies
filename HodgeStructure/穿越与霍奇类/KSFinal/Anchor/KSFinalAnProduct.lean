import KSFinalAnTop

namespace KSFinal
namespace Anchor

open Finset
open scoped TensorProduct

variable {K U V : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V]
variable {ι : Type*}
variable {F : ℕ → Submodule K U} {G : ℕ → Submodule K V} {c i : ℕ}
    {W : Submodule K (U ⊗[K] V)}

variable {V' R S : Type*} [AddCommGroup V'] [Module K V']
    [NormedRing R] [TopologicalSpace S] [PreconnectedSpace S]

/-- From a special fibre estimate, continuity of the forbidden-type
projections on each coefficient space, and a family of available dual
tests, derive a decomposition by actual admissible factors at the other end. -/
theorem independent_product [Fintype ι] {b : Module.Basis ι K U} {d : ι → ℕ}
    {κ : Type*} [Fintype κ] (e : κ → U) (f : κ → U →ₗ[K] K)
    {k l : ℕ} {B : Submodule K V} {G' : ℕ → Submodule K V'}
    (hs : Splits F b d) (hF : Antitone F) (hG : Antitone G) (hG' : Antitone G')
    (m : V →ₗ[K] V')
    (hbound : Submodule.map (TensorProduct.map LinearMap.id m) W ≤ tensorLevel F G' (k+l))
    (p : ℕ → S → R) (hc : ∀ i, Continuous (p i))
    (hi : ∀ i s, p i s * p i s = p i s) (s t : S)
    (hstart : ∀ i, Submodule.map m (probes (F (i+1)) W) ≤ G' (k+l-i) → p i s = 0)
    (hend : ∀ i, p i t = 0 → probes (F (i+1)) W ≤ G (k+l-i))
    (hf : F (k+1) = ⊥) (hg : G (l+1) = ⊥)
    (h : ∀ u ∈ F k, u = ∑ i, f i u • e i)
    (he : ∀ i, e i ∈ F k) (hread : ∀ w ∈ W, ∀ i, slant (f i) w ∈ B) :
    W ≤ box (F k) B := by
  have hW := special_transfer hs hF hG' m hbound p hc hi s t hstart hend
  exact fun w hw ↦ decompose_top e f hF hG hf hg h he (hW hw) (hread w hw)

theorem gap_bounds (mu nu mv nv : ℕ) (hu : nu ≤ mu) (hv : nv ≤ mv) :
    mu + mv - min (nu+mv) (mu+nv) = max (mu-nu) (mv-nv) ∧
    mu + mv - (nu+nv) = (mu-nu) + (mv-nv) := by
  omega

end Anchor
end KSFinal
