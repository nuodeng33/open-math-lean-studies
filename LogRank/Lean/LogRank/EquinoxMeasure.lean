module

public import LogRank.EquinoxBound

/-! Control a common observation on any two subsequently chosen restrictions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Equinox

open Finset Real
open scoped Classical
open Matrix Angle Compression LogRankConjecture Volume Subtable
variable {X Y H Z J : Type} {f : X → Y → Bool}
  {U V : Finset X} {T W : Finset Y} {L A B c : ℝ} {r n k : ℕ}


open Moment
variable [Fintype H] [Fintype J] {x : X → H → ℝ} {y : Y → H → ℝ}

theorem Aligned.cover (h : Aligned f U T x y) (hp : Peak f L U T)
    (hv : V.Nonempty) (hw : W.Nonempty) (hi : V ⊆ U) (hj : W ⊆ T)
    {D : Matrix J H ℝ} (hD : Contractive D) :
    |√(Moment.avg V (fun i => test D (x i))) - √(Moment.avg W (fun j => test D (y j)))| ≤
      √((4 + 2 * penalty U V T W)/L) := by
  have hh := distance (layer V x) (layer W y) hD
  rw [h.exact hv hw hi hj,layer_test,layer_test,layer_mass,layer_mass] at hh
  apply hh.trans (Real.sqrt_le_sqrt ?_)
  have h₁ := avg_le hv (fun i hi' => h.left_cap hp i (hi hi'))
  have h₂ := avg_le hw (fun j hj' => h.right_cap hp j (hj hj'))
  have he := hp.relative hv hw
  simp only [div_eq_mul_inv] at h₁ h₂ he ⊢
  linarith only [h₁,h₂,he]

theorem Aligned.left_cover (h : Aligned f U T x y) (hp : Peak f L U T)
    (hv : V.Nonempty) (hi : V ⊆ U) {D : Matrix J H ℝ} (hD : Contractive D) :
    |√(Moment.avg V (fun i => test D (x i))) - √(Moment.avg U (fun i => test D (x i)))| ≤
      √((4 + 2*log ((U.card:ℝ) / V.card))/L) := by
  have hh := h.cover hp hv h.col hi Subset.rfl hD
  rwa [← h.same hD,penalty,div_self (card_real h.col).ne',log_one,add_zero] at hh

end LogRank.Equinox
