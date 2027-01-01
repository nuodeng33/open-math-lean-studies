import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Image

namespace TwinRows

open Function Finset
open scoped Classical

variable {I V : Type*}

noncomputable def cells (f : I × Bool → V × Bool) (i : I) : Finset V :=
  univ.image fun b => (f (i,b)).1

theorem cell_iff (f : I × Bool → V × Bool) (i : I) (v : V) :
    v ∈ cells f i ↔ ∃ b, (f (i,b)).1 = v := by simp [cells]; grind

theorem covers (f : I × Bool → V × Bool) (hf : Injective f) (S : Finset I) :
    S.card ≤ (S.biUnion (cells f)).card := by
  have hh : (S ×ˢ (univ : Finset Bool)).image f ⊆
      S.biUnion (cells f) ×ˢ (univ : Finset Bool) := by
    intro y hy
    obtain ⟨⟨i,b⟩,hh,rfl⟩ := mem_image.mp hy
    exact mem_product.mpr ⟨mem_biUnion.mpr
      ⟨i,(mem_product.mp hh).1,(cell_iff f i _).mpr ⟨b,rfl⟩⟩,mem_univ _⟩
  have ht := card_le_card hh
  simpa only [card_image_of_injective _ hf,card_product,card_univ,Fintype.card_bool,
    Nat.mul_le_mul_right_iff (show 0 < 2 by decide)] using ht

end TwinRows
