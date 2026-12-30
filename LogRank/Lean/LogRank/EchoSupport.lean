module

public import LogRank.StableSupport

/-! The ordinary rank alone controls every nonempty linear support
in the selected table, including an arbitrary signed row displacement. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Echo

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture
variable {X Y Z E I : Type} {f : X → Y → Bool} {a b d h k m n r s t : ℕ}


private theorem power {N v : ℕ} (ha : 0 < a) (hr : 2 ≤ r)
    (h : (N-v) * r^a ≤ N * (r-1)^a) : N ≤ v*r := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  have hn : (N-v)*r ≤ N*(r-1) := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < r^k)
    rw [mul_assoc,mul_comm r,← pow_succ,mul_assoc,mul_comm (r-1)]
    apply h.trans
    rw [pow_succ]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.sub_le _ _) _))
  rw [Nat.sub_mul,Nat.mul_sub,mul_one] at hn
  have hu : N ≤ N*r := Nat.le_mul_of_pos_right _ (by omega)
  omega

variable [Fintype X] [Fintype Y]

theorem support (hs : Stable f d a) (ha : 0 < a) (hr : 2 ≤ (bitMatrix f).rank)
    {S : Finset X} (h : Exposes (bitMatrix f) univ S) :
    Fintype.card X ≤ S.card * (bitMatrix f).rank := by
  have hlt : (bitMatrix (block f (univ \ S) univ)).rank < (bitMatrix f).rank := by
    let P := (bitMatrix f).submatrix (Subtype.val : ↥(univ \ S) → X) id
    have hd : P.rank < (bitMatrix f).rank :=
      h.decrease.trans_le ((bitMatrix f).rank_submatrix_le _ _)
    exact (P.rank_submatrix_le id (Subtype.val : ↥(univ : Finset Y) → Y)).trans_lt hd
  have hq : stableRank (block f (univ \ S) univ) ≤ (bitMatrix f).rank-1 := by
    unfold stableRank
    omega
  have hb := (hs.rank (univ \ S) univ).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq _))
  rw [show stableRank f = (bitMatrix f).rank from max_eq_right (by omega),
    card_sdiff_of_subset (subset_univ _),card_univ,card_univ,
    Nat.mul_right_comm,Nat.mul_right_comm (Fintype.card X)] at hb
  let _ := hs.right
  exact power ha hr (Nat.le_of_mul_le_mul_right hb Fintype.card_pos)

end LogRank.Echo
