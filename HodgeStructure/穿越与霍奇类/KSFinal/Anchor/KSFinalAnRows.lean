import KSFinalAnSpecial

namespace KSFinal
namespace Anchor

open Finset
open scoped TensorProduct

variable {K U V : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V]
variable {ι : Type*}
variable {F : ℕ → Submodule K U} {G : ℕ → Submodule K V} {c i : ℕ}
    {W : Submodule K (U ⊗[K] V)}

def box (A : Submodule K U) (B : Submodule K V) : Submodule K (U ⊗[K] V) :=
  Submodule.span K {w | ∃ (u : U) (v : V), u ∈ A ∧ v ∈ B ∧ w = u ⊗ₜ[K] v}

lemma box.pure {A : Submodule K U} {B : Submodule K V}
    {u : U} {v : V} (hu : u ∈ A) (hv : v ∈ B) : u ⊗ₜ[K] v ∈ box A B :=
  Submodule.subset_span ⟨u,v,hu,hv,rfl⟩

variable [Fintype ι] (e : ι → U) (f : ι → U →ₗ[K] K)

noncomputable def rebuild (w : U ⊗[K] V) :=
  ∑ i, e i ⊗ₜ[K] slant (f i) w

lemma rebuild_pure (u : U) (v : V) :
    rebuild e f (u ⊗ₜ[K] v) = (∑ i, f i u • e i) ⊗ₜ[K] v := by
  simp only [rebuild, slant_pure, ← TensorProduct.smul_tmul, TensorProduct.sum_tmul]

lemma rebuild_add (x y : U ⊗[K] V) :
    rebuild e f (x+y) = rebuild e f x + rebuild e f y := by
  simp only [rebuild, map_add, TensorProduct.tmul_add, sum_add_distrib]

lemma rebuild_smul (t : K) (x : U ⊗[K] V) :
    rebuild e f (t • x) = t • rebuild e f x := by
  simp only [rebuild, map_smul, TensorProduct.tmul_smul, Finset.smul_sum]

theorem remainder {A R : Submodule K U} {D : Submodule K V}
    (h : ∀ u ∈ A, u - ∑ i, f i u • e i ∈ R)
    {w : U ⊗[K] V} (hw : w ∈ box A D) :
    w - rebuild e f w ∈ box R D := by
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u,v,hu,hv,rfl⟩ := hx
    rw [rebuild_pure, ← TensorProduct.sub_tmul]
    exact box.pure (h u hu) hv
  | zero => simp [rebuild]
  | add x y _ _ ix iy =>
    rw [rebuild_add, add_sub_add_comm]
    exact Submodule.add_mem _ ix iy
  | smul t x _ ix =>
    rw [rebuild_smul, ← smul_sub]
    exact Submodule.smul_mem _ _ ix

theorem with_radical {A R : Submodule K U} {B D : Submodule K V}
    (h : ∀ u ∈ A, u - ∑ i, f i u • e i ∈ R)
    (he : ∀ i, e i ∈ A) {w : U ⊗[K] V} (hw : w ∈ box A D)
    (hf : ∀ i, slant (f i) w ∈ B) :
    w ∈ box A B ⊔ box R D := by
  have hfirst : rebuild e f w ∈ box A B :=
    Submodule.sum_mem _ (fun i _ ↦ box.pure (he i) (hf i))
  exact Submodule.mem_sup.mpr ⟨_, hfirst, _, remainder e f h hw, add_sub_cancel _ _⟩

end Anchor
end KSFinal
