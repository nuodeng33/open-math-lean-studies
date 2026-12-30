module

public import LogRank.SlotMenuJoinRank

/-! Augment a unit mask by the index of a translation. Only its number of distinct indices is charged. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.JointAddress

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open PairBlock Angle SlotMove SlotMenu SlotMix PairLaw
variable {D L M T : Type} {s g ℓ : ℕ} {t ε : ℝ}

variable [Fintype I] [Fintype L]

def tag (u : X → L) : Matrix X L ℝ := Matrix.of fun x j => if u x = j then 1 else 0

theorem tag_dot (u : X → L) (x i : X) :
    tag u x ⬝ᵥ tag u i = if u x = u i then 1 else 0 := by
  simp only [dotProduct,tag,of_apply,ite_mul,one_mul,zero_mul]
  rw [sum_eq_single_of_mem (u x) (mem_univ _)]
  · simp [eq_comm]
  intro j _ hj
  simp [Ne.symm hj]

def marked (u : X → L) (P : Matrix X I ℝ) := jointRows P (tag u)

theorem marked_dot (u : X → L) (P : Matrix X I ℝ) (x i : X) :
    marked u P x ⬝ᵥ marked u P i =
      if u x = u i then P x ⬝ᵥ P i else 0 := by
  rw [marked,jointRows_dot,tag_dot,mul_ite,mul_one,mul_zero]

theorem marked_unit (u : X → L) {P : Matrix X I ℝ} (hp : ∀ x, P x ⬝ᵥ P x = 1) (x : X) :
    marked u P x ⬝ᵥ marked u P x = 1 := by rw [marked_dot,ite_eq_left rfl,hp]

theorem marked_rank [Fintype X] (u : X → L) (P : Matrix X I ℝ) :
    (marked u P).rank ≤ P.rank * Fintype.card L :=
  (jointRows_rank P (tag u)).trans (Nat.mul_le_mul_left _ (rank_le_card_width _))

end LogRank.JointAddress
