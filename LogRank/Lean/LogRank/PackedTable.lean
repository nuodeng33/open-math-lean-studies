module

public import LogRank.PenaltyOrders

/-! A failure of log-rank will give tables satisfying the old
simultaneous obstructions and the new moment conditions together. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Correlation

open LogRank.Positive Finset
variable {X Y : Type} [Fintype X] [Fintype Y]
    {f : X → Y → Bool} {b : Bool} {R H : ℕ}

structure Packed (f : X → Y → Bool) (H : ℕ) : Prop where
  rank : 2 ≤ (bitMatrix f).rank
  size : height (bitMatrix f).rank ≤ H
  large : H^8 ≤ (bitMatrix f).rank
  stable : Stable f H (hardExponent H)
  density : ∃ b e, Calibrated f b (256*H) (order H) e
  primal : Joint f H
  dual : Joint (Function.swap f) H
  left : Strong f H
  right : Strong (Function.swap f) H

theorem packed (hr : 2 ≤ (bitMatrix f).rank) (hh : height (bitMatrix f).rank ≤ H)
    (hs : Stable f H (hardExponent H)) {e : ℝ}
    (hc : Calibrated f b (256*H) (order H) e) :
    Packed f H := by
  have hl := hs.large_joint hr hh
  have hx : height (bitMatrix (Function.swap f)).rank ≤ H := by rwa [swap_rank]
  have hu := hs.swap.large_joint (by rwa [swap_rank]) hx
  exact ⟨hr,hh,hl.1,hs,⟨b,e,hc⟩,hl.2,hu.2,hc.strong hs hh,hc.swap.strong hs.swap hx⟩

def Family : Prop :=
  ∀ A p : ℕ, ∃ (X Y : Type) (_ : Fintype X) (_ : Fintype Y) (f : X → Y → Bool) (H : ℕ),
    A*height (bitMatrix f).rank^p ≤ H ∧ Packed f H

theorem Family.joint (h : Family) : JointObstructions := by
  intro A p
  obtain ⟨X,Y,_,_,f,H,hv,hf⟩ := h A p
  exact ⟨X,Y,inferInstance,inferInstance,hf.stable.left,hf.stable.right,f,H,
    hv,hf.size,hf.large,hf.rank,hf.primal,hf.dual⟩

end LogRank.Correlation
