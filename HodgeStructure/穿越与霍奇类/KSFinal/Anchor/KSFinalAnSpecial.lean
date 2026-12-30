import KSFinalAnOpen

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

/-- Each projection detects the forbidden types inside a coefficient space.
Its two end values can concern different filtrations. -/
theorem special_transfer [Fintype ι] {b : Module.Basis ι K U} {d : ι → ℕ}
    {G' : ℕ → Submodule K V'}
    (hs : Splits F b d) (hF : Antitone F) (hG' : Antitone G')
    (m : V →ₗ[K] V')
    (hbound : Submodule.map (TensorProduct.map LinearMap.id m) W ≤ tensorLevel F G' c)
    (p : ℕ → S → R) (hc : ∀ i, Continuous (p i))
    (hi : ∀ i s, p i s * p i s = p i s) (s t : S)
    (hstart : ∀ i, Submodule.map m (probes (F (i+1)) W) ≤ G' (c-i) → p i s = 0)
    (hend : ∀ i, p i t = 0 → probes (F (i+1)) W ≤ G (c-i)) :
    W ≤ tensorLevel F G c := by
  apply transfer hs hF hG' m hbound
  exact fun i h ↦ hend i (projection_propagates (hc i) (hi i) (hstart i h) t)

/-- On a single supported sector, the ambient upper bound forces exactly
the predicted index on every coefficient. -/
theorem force_left [Fintype ι] {b : Module.Basis ι K U} {d : ι → ℕ}
    (hs : Splits F b d) (hF : Antitone F) (hG : Antitone G)
    {u : U} {v : V} {r : ℕ} (hv : v ∉ G (r+1))
    (h : u ⊗ₜ[K] v ∈ tensorLevel F G c) :
    u ∈ F (c-r) := by
  rw [← b.sum_repr u]
  refine Submodule.sum_mem _ ?_
  intro i _
  by_cases hi : c-r ≤ d i
  · exact Submodule.smul_mem _ _ (hF hi (hs.inside i))
  have hz := tensorLevel.probes_le hF hG c (d i)
    (probes.read (hs.cuts i) h)
  rw [slant_pure] at hz
  have hk : b.coord i u = 0 := by
    by_contra hn
    apply hv
    have hl := hG (show r + 1 ≤ c - d i by omega) hz
    have he := (G (r+1)).smul_mem (b.coord i u)⁻¹ hl
    simpa only [inv_smul_smul₀ hn] using he
  rw [Module.Basis.coord_apply] at hk
  rw [hk, zero_smul]
  exact Submodule.zero_mem _

end Anchor
end KSFinal
