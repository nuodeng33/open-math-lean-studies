module

public import LogRank.TurnsPrice
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Exact limiting rank exponent at each fixed message budget. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Turns

open Finset Real
open scoped Classical
variable {X Y U V : Type} {a b k m n d r s t w : ℕ} {f : X → Y → Bool}

open LogRankConjecture

theorem floor (hk : 1 ≤ k) (hr : 2*17^k ≤ r) :
    ((r:ℝ)+1)^(k:ℝ)⁻¹ ≤ 16*price k r := by
  obtain ⟨l,hl,hu,he⟩ := realizes hk r
  obtain ⟨X,_,_,f,_,hf,_,hh⟩ := hard_rank hk hr
  obtain ⟨w,_,hw,hb⟩ := hh l hl.le (Or.inl (hu _ _ _ hf.le))
  rw [← he]
  exact hw.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hb) (by positivity))

theorem ceiling (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ,
      (price k r:ℝ)+1 ≤ C*((r:ℝ)+1)^((k:ℝ)⁻¹+ε) := by
  obtain ⟨C,hC,h⟩ := all_upper k hk hε
  refine ⟨C,hC,fun r => ?_⟩
  obtain ⟨l,hl,hw,hp⟩ := h r
  exact le_trans (add_le_add (Nat.cast_le.mpr (price_le hl hp)) le_rfl) hw

theorem log_floor (hk : 1 ≤ k) (hr : 2*17^k ≤ r) :
    (k:ℝ)⁻¹*log ((r:ℝ)+1) ≤ log 16 + log ((price k r:ℝ)+1) := by
  rw [← log_rpow (by positivity),← log_mul (by positivity) (by positivity)]
  exact log_le_log (by positivity) ((floor hk hr).trans
    (mul_le_mul_of_nonneg_left (by simp) (by norm_num)))

open Filter Topology

/-- The exact power of rank for every fixed positive message count. -/
theorem exponent (hk : 1 ≤ k) :
    Tendsto (fun r : ℕ => log ((price k r:ℝ)+1) / log ((r:ℝ)+1)) atTop (𝓝 (k:ℝ)⁻¹) := by
  have ht : Tendsto (fun r : ℕ => log ((r:ℝ)+1)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_atTop_mono
      (fun r : ℕ => le_add_of_nonneg_right (a := (r:ℝ)) zero_le_one)
      tendsto_natCast_atTop_atTop)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [eventually_ge_atTop (2*17^k),ht.eventually (eventually_gt_atTop 0),
      (ht.const_div_atTop (log 16)).eventually_lt_const (sub_pos.mpr ha)] with r hr h₀ he
    rw [div_lt_iff₀ h₀] at he
    rw [lt_div_iff₀ h₀]
    linarith only [log_floor hk hr,he]
  intro a ha
  obtain ⟨ε,hε,hb⟩ := exists_between (sub_pos.mpr ha)
  obtain ⟨C,hC,h⟩ := ceiling hk hε
  filter_upwards [ht.eventually (eventually_gt_atTop 0),
    (ht.const_div_atTop (log C)).eventually_lt_const (sub_pos.mpr hb)] with r h₀ he
  rw [div_lt_iff₀ h₀] at he ⊢
  have hp := log_le_log (by positivity) (h r)
  rw [log_mul hC.ne' (by positivity),log_rpow (by positivity)] at hp
  linarith only [he,hp]

end LogRank.Turns
