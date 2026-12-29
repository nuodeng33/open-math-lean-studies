module

public import LogRank.NestedKit

/-! Construct the shared list from the block boards with an explicit rank threshold. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Nested

open Finset Matrix LogRankConjecture
open scoped Classical
open Tally
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {N a p u g s : ℕ}

open BlockLift

def degree (a : ℕ) := max 16 (4*a.sqrt+6)
def base (a : ℕ) := 131328*degree a
def ground (a : ℕ) := 2^base a

theorem feasible (ha : 2^42 ≤ a) : 2*base a ≤ a := by
  have hs : 2^21 ≤ a.sqrt := Nat.le_sqrt.mpr ha
  have hb : 2*base a ≤ 2^21*a.sqrt := by unfold base degree;omega
  exact hb.trans ((Nat.mul_le_mul_right _ hs).trans (Nat.sqrt_le a))

theorem room_board (a : ℕ) : price a < degree a * degree a := by
  have hu : 4*a.sqrt+6 ≤ degree a := le_max_right _ _
  unfold price
  exact lt_of_lt_of_le (by nlinarith only [Nat.lt_succ_sqrt' a])
    (Nat.mul_le_mul hu hu)

theorem board (a : ℕ) : Nonempty (Source (Square (64*degree a)) (ground a) a) := by
  obtain ⟨B⟩ := board_exists (show 0 < 64*degree a by unfold degree; omega)
  have hm : 16 ≤ degree a := le_max_left _ _
  have hc : BlockLift.capacity (64*degree a) ≤ ground a :=
    (capacity_le _).trans (Nat.pow_le_pow_right (by decide)
      (show 2052*(64*degree a) ≤ base a by unfold base;omega))
  obtain ⟨L,R,h⟩ := Tally.partition B hc
  have he : incidence L R = relation B := funext fun x => funext fun y =>
    Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans (h.accept x y).symm)
  refine ⟨⟨L,R,he.symm ▸ h,?_⟩⟩
  rw [he]
  refine ⟨relation_diag B (by omega),fun S hs => ?_⟩
  by_cases hz : 0 < S.card
  · exact (Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide : 1 < 2)
      (room_board a)) hz).trans_le
        (independent_card rfl hm (rich_relation B) hs)
  rw [Nat.eq_zero_of_le_zero (Nat.le_of_not_gt hz),mul_zero]
  exact Fintype.card_pos

/-- The list is fixed before n, the exact rank r and the selection e. -/
theorem exists_uniform (ha : ground a ≤ 2^a) : ∃ K : Kit a (ground a), Uniform K := by
  obtain ⟨P⟩ := board a
  obtain ⟨w,h⟩ := choose_list P ha
  exact ⟨_,h.uniform⟩

end LogRank.Nested
