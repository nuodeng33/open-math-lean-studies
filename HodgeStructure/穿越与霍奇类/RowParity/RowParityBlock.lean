import RowParityFlip

namespace RowParity

open Finset
open scoped Classical

variable {κ : Type*} {F : Finset (Finset κ)}

abbrev BlockRows (F : Finset (Finset κ)) := Σ b : ↥F, (↥b.val → Bool)

noncomputable def bits (F : Finset (Finset κ)) (r : BlockRows F) (j : κ) : Bool :=
  if h : j ∈ r.1.val then r.2 ⟨j,h⟩ else false

theorem bits_in {r : BlockRows F} {j : κ} (h : j ∈ r.1.val) :
    bits F r j = r.2 ⟨j,h⟩ := dite_eq_left h

theorem bits_on {r : BlockRows F} {j : κ} (h : bits F r j = true) : j ∈ r.1.val := by
  by_contra e
  rw [bits,dite_eq_right e] at h
  contradiction

theorem row_count (F : Finset (Finset κ)) :
    Fintype.card (BlockRows F) = ∑ b ∈ F, 2 ^ b.card := by
  unfold BlockRows
  rw [Fintype.card_sigma]
  simp
  exact Finset.sum_attach F (fun b => 2 ^ b.card)

end RowParity
