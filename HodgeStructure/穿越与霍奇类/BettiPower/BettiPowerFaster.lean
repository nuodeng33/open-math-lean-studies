import BettiPowerTranslate

noncomputable section
namespace BettiPower
open Real

variable {I J : Type*} [Fintype I] [Fintype J] (F : J → I → ℝ)

variable [Nonempty I] [Nonempty J]

/-- Only a cofinal family of heights is required for a positive test. -/
def Beats (F : J → I → ℝ) (i : I) (α : ℝ) :=
  ∀ T : ℝ, ∃ t > T, Attain F i t (-(1+α) * (dim J*t))

theorem speed_limit {i : I} {α : ℝ} (h : Beats F i α) (hs : Strong F) :
    α * dim J ≤ dim I := by
  by_contra! hb
  obtain ⟨T,_,hu⟩ := threshold_lower F hs i (sub_pos.mpr hb)
  obtain ⟨t,ht,hh⟩ := h T
  apply hu t ht
  convert hh using 1
  ring_nf

theorem faster_forces {Target : Prop} {i : I} {α : ℝ}
    (on_missing : ¬ Target → Strong F) (h : Beats F i α) (gap : dim I < α * dim J) :
    Target := by
  by_contra hf
  exact gap.not_ge (speed_limit F h (on_missing hf))

theorem all_slower {i : I} {α : ℝ} (hs : Strong F) (gap : α * dim J < dim I) :
    Beats F i α := by
  obtain ⟨T,_,hu⟩ := threshold_upper F hs i (sub_pos.mpr gap)
  intro B
  let t := max B T + 1
  refine ⟨t,by unfold t; linarith [le_max_left B T],?_⟩
  have ht : T < t := by unfold t; linarith [le_max_right B T]
  convert hu t ht using 1
  ring_nf

theorem unbounded_rows {Target : Prop} {i : I} {α : ℝ} {b : ℝ}
    (h : Beats F i α) (on_missing : ¬ Target → Strong F)
    (card_bound : dim I ≤ b) (many : b < α * dim J) : Target :=
  faster_forces F on_missing h (card_bound.trans_lt many)

end BettiPower
