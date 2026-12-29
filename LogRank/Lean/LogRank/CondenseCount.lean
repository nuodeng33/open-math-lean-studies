module

public import LogRank.CondenseTree

/-! A full tree records at most twice the rank-plus-one at the root and six times its leaf budget per level. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Condense

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {f : X → Y → Bool} {w : Word X Y m} {K : Box X Y}
  {S T : Finset (Fin m)} {p : Rule X Y m}

def cost : ℕ → ℕ → ℕ
  | 0,d => 2*(d+1)
  | c+1,d => 2*(d+1) + 2*cost c (2^(c+1))

theorem cost_le (c d : ℕ) : cost c d ≤ 2*(d+1)+6*c*2^c := by
  induction c generalizing d with
  | zero => simp [cost]
  | succ c ih =>
    have hx := ih (2^(c+1))
    have hh := Nat.two_pow_pos c
    rw [cost,pow_succ,show 6*(c+1) = 6*c+6 by omega,add_mul (6*c),← mul_assoc (6*c)]
    rw [pow_succ] at hx
    omega

theorem choices_le (f : X → Y → Bool) (m d : ℕ) :
    (choices f m d).card ≤ 2^(1+height m*(2*(d+1))) := by
  unfold choices
  apply card_image_le.trans
  simp only [card_univ,Ticket,Fintype.card_prod,Fintype.card_bool,Subtable.Index,
    Fintype.card_fun,Fintype.card_option,Fintype.card_fin]
  rw [pow_add 2 1,pow_one,← pow_add,← two_mul,pow_mul 2]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (lt_two_height _) _)

theorem count (f : X → Y → Bool) (m c d : ℕ) :
    (pool f m c d).card ≤ 2^((height m+2)*cost c d) := by
  induction c generalizing d with
  | zero =>
    rw [pool,cost]
    exact (choices_le f m d).trans (Nat.pow_le_pow_right (by decide) (by rw [add_mul];omega))
  | succ c ih =>
    let Q := choices f m d
    let L := pool f m c (2^(c+1))
    have hh : Q.card ≤ 2^(1+height m*(2*(d+1))) := choices_le _ _ _
    have hl : L.card ≤ 2^((height m+2)*cost c (2^(c+1))) := ih _
    have hp : 1 ≤ 2^((height m+2)*cost c (2^(c+1))) := Nat.two_pow_pos _
    rw [pool]
    apply (card_union_le _ _).trans
    apply (Nat.add_le_add hh card_image_le).trans
    rw [card_product,card_product,card_product,card_univ,Fintype.card_bool]
    apply (Nat.add_le_add le_rfl (Nat.mul_le_mul_left 2
      (Nat.mul_le_mul hh (Nat.mul_le_mul hl hl)))).trans
    let u := 1+height m*(2*(d+1))
    let v := (height m+2)*cost c (2^(c+1))
    have hs : 2^u ≤ (2:ℕ)^u*(2^v*2^v) :=
      Nat.le_mul_of_pos_right _ (Nat.mul_pos hp hp)
    have he : 2^u+2*(2^u*(2^v*2^v)) ≤ (4:ℕ)*(2^u*(2^v*2^v)) := by omega
    apply he.trans
    rw [show 4 = (2:ℕ)^2 from rfl,← pow_add 2 v v,← pow_add,← pow_add]
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    unfold u v
    rw [cost]
    nlinarith only [Nat.zero_le d]

end LogRank.Condense
