import KSFinalAnRows

namespace KSFinal
namespace Anchor

open Finset
open scoped TensorProduct

variable {K U V : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V]
variable {ι : Type*}
variable {F : ℕ → Submodule K U} {G : ℕ → Submodule K V} {c i : ℕ}
    {W : Submodule K (U ⊗[K] V)}

theorem top_level {k l : ℕ} (hF : Antitone F) (hG : Antitone G)
    (hf : F (k+1) = ⊥) (hg : G (l+1) = ⊥) :
    tensorLevel F G (k+l) ≤ box (F k) (G l) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i,u,v,hu,hv,rfl⟩
  change u ⊗ₜ[K] v ∈ box _ _
  by_cases h1 : k+1 ≤ i
  · have he := hF h1 hu
    rw [hf, Submodule.mem_bot] at he
    simp [he]
  by_cases h2 : l+1 ≤ k+l-i
  · have he := hG h2 hv
    rw [hg, Submodule.mem_bot] at he
    simp [he]
  exact box.pure (hF (by omega : k ≤ i) hu) (hG (by omega : l ≤ k+l-i) hv)

variable {κ : Type*} [Fintype κ] (e : κ → U) (f : κ → U →ₗ[K] K)

theorem decompose {A : Submodule K U} {B D : Submodule K V}
    (h : ∀ u ∈ A, u = ∑ i, f i u • e i)
    (he : ∀ i, e i ∈ A) {w : U ⊗[K] V} (hw : w ∈ box A D)
    (hf : ∀ i, slant (f i) w ∈ B) : w ∈ box A B := by
  have hbot : box (⊥ : Submodule K U) D = ⊥ := by
    refine bot_unique (Submodule.span_le.mpr ?_)
    rintro _ ⟨u,v,hu,_,rfl⟩
    rw [Submodule.mem_bot] at hu
    simp [hu]
  have h' : ∀ u ∈ A, u - ∑ i, f i u • e i ∈ (⊥ : Submodule K U) :=
    fun u hu ↦ by rw [Submodule.mem_bot]; exact sub_eq_zero.mpr (h u hu)
  simpa [hbot] using with_radical e f h' he hw hf

theorem decompose_top {k l : ℕ} {B : Submodule K V} (hF : Antitone F) (hG : Antitone G)
    (hf : F (k+1) = ⊥) (hg : G (l+1) = ⊥)
    (h : ∀ u ∈ F k, u = ∑ i, f i u • e i)
    (he : ∀ i, e i ∈ F k) {w : U ⊗[K] V} (hw : w ∈ tensorLevel F G (k+l))
    (hs : ∀ i, slant (f i) w ∈ B) : w ∈ box (F k) B :=
  decompose e f h he ((top_level hF hG hf hg) hw) hs

end Anchor
end KSFinal
