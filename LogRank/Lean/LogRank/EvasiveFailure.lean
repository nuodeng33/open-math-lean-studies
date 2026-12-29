module

public import LogRank.EvasiveSpread

/-! If every list fails, one length and one pattern of positions account for many rank-deficient tuples. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Evasive

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {M : Matrix X Y ℝ} {a : Fin m → X} {g : ℕ}

open Sample

theorem failure [Fintype X] [Nonempty X] (h : ¬ ∃ a : Fin m → X, Spread M r g a) :
    ∃ k : ℕ, 0 < k ∧ k ≤ r ∧ ∃ S : Finset (Fin k → X),
      Fintype.card X^k ≤ ((r+1)*m^k)*S.card ∧
      ∀ z ∈ S, g*(M.submatrix z id).rank+k ≤ g*k := by
  let P (k : Fin (r+1)) (v : Fin m → X) := 0 < k.val ∧
    ∃ e : Fin k.val ↪ Fin m, g*(M.submatrix (v ∘ e) id).rank+k.val ≤ g*k.val
  have hh (z : Fin m → X) (_ : z ∈ univ) : ∃ k, P k z := by
    by_contra! hc
    apply h
    refine ⟨z,fun k hk hr e => ?_⟩
    exact lt_of_not_ge fun ht => hc ⟨k,Nat.lt_succ_of_le hr⟩ ⟨hk,e,ht⟩
  obtain ⟨k,S,_,hc,hS⟩ := fix_code univ univ_nonempty P hh
  rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at hc
  have hp : S.Nonempty := card_pos.mp
    (Nat.pos_of_mul_pos_left ((Nat.pow_pos Fintype.card_pos).trans_le hc))
  obtain ⟨z,hz⟩ := hp
  obtain ⟨e,T,_,ht,hT⟩ := fix_code S ⟨z,hz⟩
    (fun e : Fin k.val ↪ Fin m => fun v => g*(M.submatrix (v ∘ e) id).rank+k.val ≤ g*k.val)
    (fun v hv => (hS v hv).2)
  have hx : Fintype.card X^m ≤ ((r+1)*m^k.val)*T.card := by
    rw [mul_assoc]
    exact hc.trans (Nat.mul_le_mul_left _ (ht.trans
      (Nat.mul_le_mul_right _ (card_emb_le _ _))))
  obtain ⟨_,U,hu,hU⟩ := leave e T hx
  refine ⟨k.val,(hS z hz).1,Nat.le_of_lt_succ k.isLt,U,hu,fun v hv => ?_⟩
  obtain ⟨w,hw,rfl,_⟩ := hU v hv
  exact hT w hw

end LogRank.Evasive
