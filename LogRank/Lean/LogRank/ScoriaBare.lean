module

public import LogRank.ScoriaBase

/-! A bound at every time, including the terminal interval where the additive tail can be large. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Scoria

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Brook Square.Fast.Sobolev
open Iris Mica Set Kelvin
variable {Z I T : Type} [Fintype Z] [Fintype I] [Fintype T] {d h k K s n N N₀ j m l : ℕ}
    {u f : Coef Z h} {P : Op Z h} {A B : Matrix (Key Z h) I ℝ}
    {a b ρ ε δ t α μ η ξ κ₀ κ₁ X c e : ℝ} {times : T → ℝ}
    {old F : T → Op Z h} {z : Fin n → Ray u N₀ j} {φ : ℝ → ℝ}

def bare (h : ℕ) := (2:ℝ)^(15*h) * ((2:ℝ)^h * (exp h * (h+1)))

theorem axes_cap {U V : Op Z h} (hu : U*Uᵀ = 1) (hv : V*Vᵀ = 1)
    {w : Axis Z h → ℝ} (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) :
    ((2:ℝ) • (1 : Op Z h) - axisCov U V w).PosSemidef := by
  have he := Iris.axisCov_le (x := (1 : Axis Z h → ℝ)) (δ := 0) (c := 1) (w := w)
    hu hv (fun i => by
      rw [Pi.one_apply,one_mul,zero_div,add_zero]
      exact pow_le_one₀ (hw i).1 (hw i).2)
  rwa [axes_both_one hu hv,one_smul,zero_smul,add_zero] at he

theorem price_off {U V : Op Z h} (hu : U*Uᵀ = 1) (hv : V*Vᵀ = 1)
    {w : Axis Z h → ℝ} (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (hf : en (dilate ((h:ℝ)*α) f) ≤ 1) (ha : 1 ≤ α) :
    Mica.score h 0 (physicalPacket (√(h:ℝ)*α) (concat f f)) (axisCov U V w) ≤
      (2:ℝ)^h * (exp h * (h+1)) := by
  apply (score_mono (axisCov_pos U V w) (PosSemidef.one.smul
    (by norm_num : (0:ℝ) ≤ 2)) (axes_cap hu hv hw) _ h 0).trans
  apply (score_scale PosSemidef.one (by norm_num : (1:ℝ) ≤ 2) _ h).trans
  exact mul_le_mul_of_nonneg_left (Virga.bare_price hf ha) (by positivity)

theorem bare_square (hf : en (dilate ((h:ℝ)*α) f) ≤ 1)
    (hz : f (Jet.empty Z h) = 0) (ha : 1 ≤ α) (ht : t ≤ bandTime (N+1))
    (u : Coef Z h) (B : Matrix (Key Z h) I ℝ) (κ₀ κ₁ : ℝ) :
    sqMean h (signal u B κ₀ κ₁ α N (concat f f) t) ≤ bare h := by
  have he : concat f f (Jet.empty Z h) = 0 := by rw [concat_nil,hz,zero_mul]
  apply (Virga.actual_field he ha ht (kernel u) B κ₀ κ₁).trans
  exact mul_le_mul_of_nonneg_left (price_off (AxisFlow.axes_left_of _)
    (AxisFlow.axes_left_of _) (weights_ok _ ht) hf ha) (by positivity)

end LogRank.Scoria
