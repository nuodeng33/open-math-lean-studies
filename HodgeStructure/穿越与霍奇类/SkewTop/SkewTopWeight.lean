import SkewTopSign

namespace SkewTop

open Equiv Equiv.Perm
variable {n : ℕ}
open Module
variable {V : Type*} [AddCommGroup V] [Module ℚ V] {B : Form V}

def total (B : Form V) (z : Sites n → V) : ℚ := ∑ σ, value B z σ

theorem total_recipes {w : Fin n → Bool → V} (hw : Standard B w) :
    total B (slot w) = ∑ r : Recipe n, value B (slot w) (wire r) := by
  classical
  let f : Recipe n ↪ Perm (Sites n) := ⟨wire, unique⟩
  have h : ∑ r : Recipe n, value B (slot w) (wire r) =
      ∑ σ ∈ Finset.univ.map f, value B (slot w) σ := (Finset.sum_map Finset.univ f (value B (slot w))).symm
  rw [h, total]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro σ _ hne
  apply separated hw
  intro ht
  obtain ⟨r,hr⟩ := all_recipes ht
  exact hne (Finset.mem_map.mpr ⟨r, Finset.mem_univ _,hr⟩)

end SkewTop
