module

public import LogRank.TurnsSecond

/-! Give the rows a single price, then charge all column restrictions against that price. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Turns

open Finset Real
open scoped Classical
variable {X Y U V : Type} {a b k m n d r s t w : ℕ} {f : X → Y → Bool}

open LogRankConjecture

theorem add_message (ih : Stage d b m w) (hb : 0 < b) (hd : 2*b*(d+1) ≤ w) :
    Stage d b (m+1) w := by
  intro X Y _ _ f r hr hc hh hu
  have hw := (height_pos r).trans_le hh
  let τ := (w:ℝ)/(r+1)
  have ht : 0 < τ := by unfold τ; positivity
  have ha : τ*r ≤ w := by
    unfold τ
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by simp) (by positivity)
  apply Play.widen (a:=2*w+height r) _ (by omega)
  apply cut hr
  intro S hS
  obtain ⟨T,hT,hne,he,hr',hs⟩ := Mail.select hr ht hS
  have : Nonempty ↥T := ⟨⟨hne.choose,hne.choose_spec⟩⟩
  let g := fun (i : ↥T) y => f i y
  have hg : (commMatrix g).rank ≤ r := (Mail.col_finrank g).symm.trans_le hr'
  have hm : detCommComplexity g ≤ d :=
    ((computes_min f).pullInputs (fun i : ↥T => i.val) id).cost_le.trans hc
  exact ⟨T,hT,hne,Mail.mass_of_log (card_pos.mpr hS) (card_pos.mpr hne)
    (he.trans (ha.trans (Mail.nats_to_bits w))),second ih hb hd hg hm hh hu hs⟩

theorem stages (m : ℕ) (hb : 0 < b) (hd : 2*b*(d+1) ≤ w) : Stage d b m w := by
  induction m with
  | zero => exact first
  | succ m ih => exact add_message ih hb hd

end LogRank.Turns
