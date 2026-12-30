module

public import LogRank.AsymStripDrop
public import LogRank.TurnsSecond

/-! Alternating protocols with a separate budget for each side of the rectangle. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Asym

open Finset Real LogRankConjecture Turns
open scoped Classical
variable {b B r c w m : ℕ}

private def StripStage (b B c m w : ℕ) : Prop :=
  ∀ {r : ℕ}, Blocks b B r →
    ∀ {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y → Bool),
      (commMatrix f).rank ≤ r → height r ≤ w → r * height r ≤ c^m * w^2 →
        Play (schedule m w) f

private theorem on_sturdy (ih : StripStage b B c m w)
    (hc : 0 < c) (hb : 2*c*(b+1) ≤ w) (hB : B ≤ w) (h : Blocks b B r)
    {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] {f : X → Y → Bool}
    (hr : (commMatrix f).rank ≤ r) (hh : height r ≤ w)
    (hu : r * height r ≤ c^(m+1) * w^2)
    (hs : Mail.Sturdy (Submodule.span ℝ (Set.range (Mail.col f))) ((w:ℝ)/(r+1))) :
    Play (Turns.tail (m+1) w) (Function.swap f) := by
  have hw : 0 < w := lt_of_lt_of_le (height_pos r) hh
  have hx : (commMatrix (Function.swap f)).rank ≤ r := by
    change (commMatrix f).transpose.rank ≤ r
    rwa [Matrix.rank_transpose]
  rw [Turns.tail,List.replicate_succ]
  apply Play.widen (a:=B+height r+4*w) _ (by omega)
  apply batch hx
  intro S hS
  obtain ⟨T,ht,hne,he,hq⟩ := Asym.slice h hr hs (by positivity) S hS
  let g := fun i (j : ↥T) => f i j
  have hg : (commMatrix g).rank ≤ r :=
    (Matrix.rank_submatrix_le (commMatrix f) id (fun j : ↥T => j.val)).trans hr
  have hi : (commMatrix (Function.swap g)).rank ≤ (commMatrix g).rank := by
    change (commMatrix g).transpose.rank ≤ _
    exact (Matrix.rank_transpose _).le
  have hq' := hq.trans (add_le_add_left (le_add_of_nonneg_right zero_le_one) _)
  exact ⟨T,ht,hne,he,ih (h.mono le_rfl le_rfl hg) _ hi ((height_mono hg).trans hh)
    (step_arithmetic hc hb hh hu hg hq')⟩

private theorem grow (ih : StripStage b B c m w)
    (hc : 0 < c) (hb : 2*c*(b+1) ≤ w) (hB : B ≤ w) :
    StripStage b B c (m+1) w := by
  intro r h X Y _ _ f hr hh hu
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
  exact ⟨T,hT,hne,Mail.mass_of_log (card_pos.mpr hS) (card_pos.mpr hne)
    (he.trans (ha.trans (Mail.nats_to_bits w))),on_sturdy ih hc hb hB h hg hh hu hs⟩

/-- The cheap side pays for rank loss at every step. The other side only
has to fit its block name into the next message. -/
theorem stages (m : ℕ) (h : Blocks b B r) (hc : 0 < c)
    (hb : 2*c*(b+1) ≤ w) (hB : B ≤ w)
    {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y → Bool)
    (hr : (commMatrix f).rank ≤ r) (hh : height r ≤ w)
    (hu : r * height r ≤ c^m*w^2) : Play (schedule m w) f := by
  suffices hs : StripStage b B c m w from hs h f hr hh hu
  clear h f hr hh hu
  induction m with
  | zero =>
    intro r _ X Y _ _ f hr hh hu
    rw [pow_zero,one_mul,sq] at hu
    have he := Mail.tradeoff Tile.count_bound hr hh hu
    exact of_reply (he.mono (by omega : 2*w+height r ≤ 4*w) le_rfl)
  | succ m ih => exact grow ih hc hb hB

end LogRank.Asym
