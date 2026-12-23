module

public import TerminalTests.Clause

@[expose] public section
namespace MultiplicationBudget.TerminalTests
open Pools WitnessCodes Finset
noncomputable section

open scoped BigOperators
variable {r : ℕ} {S : Type} {Y : S → ℕ}
    {F : Finset (Fin r)} {U V : Fin r → Finset (Fin r)} {i j : Fin r}
variable {B : Finset (Coordinates r)} {g : Coordinates r → ℕ} {q : Octet}

lemma determines (hu : U i ⊆ F) (hv : V i ⊆ F) (hi : i ∉ F)
    (off : position i q ∉ B) (x : Coordinates r → S) (a b : S)
    (ha : clause Y B g U V i (Function.update x (position i q) a))
    (hb : clause Y B g U V i (Function.update x (position i q) b)) : Y a = Y b := by
  rw [clause,unaffected hu hv hi] at ha hb
  have eq := ha.trans hb.symm
  rcases q with ⟨⟨u,v⟩,w⟩
  cases u <;> cases v <;> cases w <;>
    simp [delta,readout,pairs,together,masked,position,Function.update] at off eq <;>
    simp only [ite_eq_right off] at eq <;> omega

def fresh (F : Finset (Fin r)) (B : Finset (Coordinates r)) :=
  (univ \ F).filter fun i => ∃ q, position i q ∉ B

lemma paid (F : Finset (Fin r)) (B : Finset (Coordinates r)) :
    8*((univ \ F) \ fresh F B).card ≤ B.card := by
  let U := ((univ \ F) \ fresh F B) ×ˢ (univ : Finset Octet)
  have sub : U.image (Function.uncurry position) ⊆ B := by
    intro a ha
    obtain ⟨⟨i,q⟩,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨ex,no⟩ := mem_sdiff.mp (mem_product.mp hi).1
    by_contra off
    exact no (mem_filter.mpr ⟨ex,q,off⟩)
  have le := card_le_card sub
  rw [card_image_of_injective _ (one_to_one _),card_product,card_univ,
    show Fintype.card Octet = 8 from by simp [Octet,Fintype.card_prod],mul_comm] at le
  exact le

end
end MultiplicationBudget.TerminalTests
