import KSFinalAnProbe

namespace KSFinal
namespace Anchor

open Finset
open scoped TensorProduct

variable {K U V : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V]
variable {ι : Type*}
variable {F : ℕ → Submodule K U} {G : ℕ → Submodule K V} {c i : ℕ}
    {W : Submodule K (U ⊗[K] V)}

lemma tensorLevel.probes_le (hF : Antitone F) (hG : Antitone G) (c i : ℕ) :
    probes (F (i+1)) (tensorLevel F G c) ≤ G (c-i) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨φ,hφ,w,hw,rfl⟩
  have h : tensorLevel F G c ≤ Submodule.comap (slant φ) (G (c-i)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j,u,v,hu,hv,rfl⟩
    change slant φ (u ⊗ₜ[K] v) ∈ G (c-i)
    rw [slant_pure]
    by_cases hj : i+1 ≤ j
    · rw [hφ u (hF hj hu), zero_smul]
      exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (hG (Nat.sub_le_sub_left (show j ≤ i by omega) c) hv)
  exact h hw

structure Splits (F : ℕ → Submodule K U) (b : Module.Basis ι K U) (d : ι → ℕ) : Prop where
  inside : ∀ i, b i ∈ F (d i)
  cuts : ∀ i u, u ∈ F (d i + 1) → b.coord i u = 0

lemma coefficient_sum [Fintype ι] (b : Module.Basis ι K U) (w : U ⊗[K] V) :
    (∑ i, b i ⊗ₜ[K] slant (b.coord i) w) = w := by
  induction w using TensorProduct.inductionOn with
  | tmul u v =>
    simp only [slant_pure, Module.Basis.coord_apply, ← TensorProduct.smul_tmul]
    rw [← TensorProduct.sum_tmul, b.sum_repr]
  | add x y ix iy =>
    simp only [map_add, TensorProduct.tmul_add, sum_add_distrib, ix, iy]

theorem probes_recover [Fintype ι] {b : Module.Basis ι K U} {d : ι → ℕ}
    (hs : Splits F b d) (h : ∀ i, probes (F (i+1)) W ≤ G (c-i)) :
    W ≤ tensorLevel F G c := by
  intro w hw
  rw [← coefficient_sum b w]
  refine Submodule.sum_mem _ ?_
  exact fun i _ ↦ tensorLevel.pure (hs.inside i) (h (d i) (probes.read (hs.cuts i) hw))

theorem probes_iff [Fintype ι] {b : Module.Basis ι K U} {d : ι → ℕ}
    (hs : Splits F b d) (hF : Antitone F) (hG : Antitone G) :
    W ≤ tensorLevel F G c ↔ ∀ i, probes (F (i+1)) W ≤ G (c-i) :=
  ⟨fun h i ↦ (probes.mono h _).trans (tensorLevel.probes_le hF hG c i), probes_recover hs⟩

end Anchor
end KSFinal
