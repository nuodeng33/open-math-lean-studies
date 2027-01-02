module

public import LogRank.MicaBare

/-! Compute the total directional price from the degree, a positive floor and the number of filters. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Mica

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Sobolev
variable {Z I T : Type} [Fintype Z] [Fintype I] [Fintype T] {d h k K s n N j : ℕ}
    {u g : Key Z h → ℝ} {P : Op Z h} {V : Matrix (Key Z h) I ℝ}
    {r a b R ρ ε δ α μ η ξ : ℝ} {τ : T → ℝ} {old F : T → Op Z h}

def budget (T : Type) [Fintype T] (h : ℕ) (ξ : ℝ) :=
  1 + (Fintype.card T:ℝ) * (2*(h:ℝ) - log ξ)

theorem budget_pos (T : Type) [Fintype T] (h : ℕ) (hx : 0 < ξ) (he : ξ ≤ 1) :
    0 < budget T h ξ := by
  have hn := log_nonpos hx.le he
  exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (by positivity)
    (sub_nonneg.mpr (hn.trans (by positivity))))

theorem budget_room (T : Type) [Fintype T] (hf : en (dilate ((h:ℝ)*α) g) ≤ 1)
    (ha : 1 ≤ α) (hx : 0 < ξ) (he : ξ ≤ 1) :
    ceiling T h ξ (physicalPacket (√(h:ℝ)*α) g) < budget T h ξ := by
  have hp (p : Packet (Key Z h)) : 0 < upper h ξ p := by
    unfold upper
    exact add_pos_of_pos_of_nonneg hx (sum_nonneg fun n _ =>
      div_nonneg (mul_nonneg (by positivity) (en_nn _)) (by positivity))
  have hh := log_le_log (hp _) (bare_upper hf ha he)
  rw [log_exp] at hh
  rw [ceiling,budget]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (sub_le_sub hh le_rfl) (by positivity))
    (lt_add_of_pos_left _ zero_lt_one)

def weightOf (h j : ℕ) (ε : ℝ) :=
  ε * √((h:ℝ)+1) * (4^h * (16:ℝ)^j)

theorem automatic (h j : ℕ) (ε : ℝ) : Jade.Active h j ε (weightOf h j ε) := by
  rw [Jade.Active,weightOf,mul_pow,mul_pow,mul_pow,sq_sqrt (by positivity)]

end LogRank.Mica
