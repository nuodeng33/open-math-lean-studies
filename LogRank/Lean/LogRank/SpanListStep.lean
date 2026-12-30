module

public import LogRank.SpanListDraw
public import LogRank.StableDrop

/-! Before the basis is complete, at least a rank reciprocal of
the original index set is available at every node. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SpanList

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture Greedy Echo
variable {X Y Z I E : Type} {f : X → Y → Bool} {a b d h k m n r s t u : ℕ}


variable [Fintype X] [Fintype Y]

def breadth (f : X → Y → Bool) := (Fintype.card X-1)/(bitMatrix f).rank+1

omit [Fintype Y] in
theorem enough [Nonempty X] (hr : 0 < (bitMatrix f).rank) :
    Fintype.card X ≤ (bitMatrix f).rank * breadth f := by
  have h : 0 < Fintype.card X := Fintype.card_pos
  have hz := Nat.mod_lt (Fintype.card X-1) hr
  have hu := Nat.mod_add_div (Fintype.card X-1) (bitMatrix f).rank
  rw [breadth,mul_add,mul_one]
  omega

theorem outside (hs : Stable f d a) (ha : 0 < a) (hr : 2 ≤ (bitMatrix f).rank)
    (A : Finset X) (hA : A.card < (bitMatrix f).rank) :
    ∃ p : Fin (breadth f) ↪ X, ∀ i, (bitMatrix f).row (p i) ∉ spanRows (bitMatrix f) A := by
  let _ := hs.left
  let _ := hs.right
  let M := bitMatrix f
  let T := univ.filter fun i => M.row i ∈ spanRows M A
  have hlt : (bitMatrix (block f T univ)).rank < M.rank := by
    have he : (bitMatrix (block f T univ)).rank ≤ rrank M T :=
      ((M.submatrix (Subtype.val : T → X) id).rank_submatrix_le id
        (Subtype.val : ↥(univ : Finset Y) → Y))
    apply he.trans_lt
    refine lt_of_le_of_lt ?_ ((rrank_card M A).trans_lt hA)
    rw [← spanRows_dim,← spanRows_dim]
    exact Submodule.finrank_mono (span_le M fun i hi => (mem_filter.mp hi).2)
  let U := Tᶜ
  have hl : Fintype.card X ≤ M.rank*U.card := by
    have hh : stableRank (block f T univ) ≤ M.rank-1 := by
      have hx : 2 ≤ M.rank := hr
      unfold stableRank
      omega
    have hb := ((hs.weaken (b:=1) ha).rank T univ).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh 1))
    rw [pow_one,pow_one,card_univ,mul_right_comm T.card,mul_right_comm (Fintype.card X),
      show stableRank f = M.rank from max_eq_right (by omega : 1 ≤ (bitMatrix f).rank)] at hb
    have h := Nat.le_of_mul_le_mul_right hb Fintype.card_pos
    have hu : Fintype.card X-U.card = T.card := by
      unfold U
      have := card_add_card_compl T
      omega
    rw [← hu,Nat.sub_mul,Nat.mul_sub,mul_one] at h
    have hm : Fintype.card X ≤ Fintype.card X*M.rank :=
      Nat.le_mul_of_pos_right _ (by unfold M;omega)
    rw [mul_comm]
    omega
  have hb : Fintype.card (Fin (breadth f)) ≤ Fintype.card ↥U := by
    rw [Fintype.card_coe,Fintype.card_fin,breadth]
    apply Nat.div_lt_iff_lt_mul (by omega : 0 < (bitMatrix f).rank) |>.mpr
    rw [mul_comm]
    exact (Nat.sub_lt Fintype.card_pos (by decide : 0 < 1)).trans_le hl
  obtain ⟨p⟩ := Function.Embedding.nonempty_of_card_le hb
  refine ⟨p.trans (Function.Embedding.subtype (· ∈ U)),fun i h => ?_⟩
  exact (mem_compl.mp (p i).property) (mem_filter.mpr ⟨mem_univ _,h⟩)

end LogRank.SpanList
