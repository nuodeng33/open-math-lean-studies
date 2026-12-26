module

public import KhanBounds.Growth

@[expose] public section
namespace MultiplicationBudget.KhanBounds
open Polynomial BudgetAsymptotics.Circuit ReverseBounds
noncomputable section

variable {D : Finset ℕ} {a b z x y n e r : ℕ}

lemma growth_low_fee (h : Crown D r x y) (ok : Choice D a b z) (low : z ≤ r)
    (cheap : fee D n a b z < 2) :
    rank D r = 0 ∧ 3*x ≤ 2*z ∧ (fee D n a b z = 0 → 2*x ≤ z) := by
  have payment := fee_lower D n a b z
  have le : rank D a ≤ rank D b := rank_le ok.ord
  have top : rank D a = 0 := by omega
  have hz : z = a+b := ok.matchTop.resolve_right fun hm =>
    (Nat.lt_add_of_pos_right ok.pos).not_ge (rank_zero top hm)
  have xa := rank_zero top h.top
  have small : a ≤ r := by omega
  have yb : y ≤ b := by
    by_contra! lt
    have := rank_lt lt h.next
    have := rank_lt h.strict h.top
    omega
  have hx := h.twice
  have rle : rank D r ≤ rank D a := rank_le small
  refine ⟨by omega,by omega,fun he => ?_⟩
  have xb := rank_zero (show rank D b = 0 by omega) h.top
  omega

lemma Good.advance (h : Good D r n e) (ok : Choice D a b z) :
    Good (insert z D) r (n+1) (e+fee D n a b z) := by
  obtain ⟨x,y,hx,hp⟩ := h
  obtain ⟨X,Y,hX,h₁,h₂⟩ := hx.advance ok
  refine ⟨X,Y,hX,?_⟩
  intro k hk
  rw [rank_insert ok.fresh] at hk
  by_cases room : k+e+2*rank D r ≤ 2*n+2
  · have he := hp k room
    omega
  have low : z ≤ r := by split at hk <;> omega
  obtain ⟨_,triple,dbl⟩ := growth_low_fee (n := n) hx ok low (by omega)
  have bound := h₂ low
  have Xbig : 2 ≤ X := by have := hX.strict; have := hX.twice; omega
  match k with
  | 0 => rw [threshold];omega
  | 1 => rw [threshold];omega
  | k+2 =>
    by_cases free : fee D n a b z = 0
    · have hg := hp k (by omega)
      have hd := dbl free
      rw [threshold]
      omega
    have hg := hp (k+1) (by omega)
    have ht : 2 * threshold (k+2) ≤ 3 * threshold (k+1) := (next_threshold (k+1)).2
    omega

lemma no_increase (h : Good D r n e) (ok : Choice D a b z) (hn : rank D r ≠ 0) :
    2 + e + 2*rank D r ≤ e + fee D n a b z + 2*rank (insert z D) r := by
  rw [rank_insert ok.fresh]
  split
  · omega
  next hlow =>
    obtain ⟨_,_,hx,_⟩ := h
    by_contra! lt
    exact hn (growth_low_fee (n := n) hx ok (not_lt.mp hlow) (by omega)).1

end
end MultiplicationBudget.KhanBounds
