import ParityHistMass

/-! Two finite-measure comparisons required before passing to a.e.
slice densities. Their constants do not depend on the history length. -/
noncomputable section
namespace MAIS.CoinLine.Parity.History
open Set Metric Finset
variable {ι : Type} {D : Dynamics ι} {n : ℕ} {r s : ℝ} {y : Plane}
  {w : Fin n → ι} {z : ListOf n}

open MeasureTheory
open scoped ENNReal Classical
variable [Fintype ι] {P : Guard ι} {T : Set ℝ}

def errorConst (W : Patch D P T r) :=
  2*ratioCost W.G W.C W.ξ * volume.real D.box + 2*Cost W.F W.H W.γ

theorem error_nn (W : Patch D P T r) : 0 ≤ errorConst W :=
  add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (ratioCost_nn W.G W.ctrl))
    measureReal_nonneg) (mul_nonneg (by norm_num) (cost_nn W))

theorem err_eq (W : Patch D P T r) :
    ENNReal.ofReal (errorConst W*r) =
      2*ENNReal.ofReal (errRad W)*ENNReal.ofReal (volume.real D.box) +
      2*ENNReal.ofReal (Cost W.F W.H W.γ * r) := by
  have he := errRad_nn W
  have he' := cost_nn W
  have hr := W.room.1.1
  have hv : 0 ≤ volume.real D.box := measureReal_nonneg
  have hh : errorConst W * r = 2*errRad W * volume.real D.box +
      2*(Cost W.F W.H W.γ * r) := by unfold errorConst errRad; ring
  rw [hh,ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_ofNat]

theorem err_part (W : Patch D P T r) (h : errRad W ≤ 1/2) :
    1+ENNReal.ofReal (errRad W) ≤ 2 := by
  have h1 := ENNReal.ofReal_le_ofReal (show 1+errRad W ≤ (2:ℝ) by linarith)
  rwa [ENNReal.ofReal_add zero_le_one (errRad_nn W),ENNReal.ofReal_one,
    ENNReal.ofReal_ofNat] at h1

theorem finite_absolute (W : Patch D P T r) (h : errRad W ≤ 1/2) (n : ℕ) :
    volume (every D P T r n) ≤ volume (survive D P T n) +
      ENNReal.ofReal (errorConst W*r) * volume T ∧
    volume (survive D P T n) ≤ volume (every D P T r n) +
      ENNReal.ofReal (errorConst W*r) * volume T := by
  obtain ⟨ha,hb⟩ := volume_copy W h n
  obtain ⟨hc,hd,_⟩ := discrepancy W n
  rw [volume_ideal W,tailloss,pow_zero,mul_one] at hc hd
  rw [ENNReal.ofReal_add zero_le_one (errRad_nn W),ENNReal.ofReal_one] at ha
  rw [ENNReal.ofReal_add zero_le_one (mul_nonneg (by norm_num) (errRad_nn W)),
    ENNReal.ofReal_one,ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat] at hb
  rw [err_eq W]
  exact charge_algebra ha hb hc hd (err_part W h) (vol_survive D P T n)

theorem finite_rare (W : Patch D P T r) (h : errRad W ≤ 1/2) (n J : ℕ) (hj : J ≤ n) :
    volume (every D P T r n) ≤
      (2*(Fintype.card (Fin J → ι):ℝ≥0∞)*ENNReal.ofReal (W.b^J)) *
        volume (survive D P T (n-J)) +
      ENNReal.ofReal ((errorConst W*r)*W.γ^J) * volume T := by
  have hh := (volume_copy W h n).1
  rw [ENNReal.ofReal_add zero_le_one (errRad_nn W),ENNReal.ofReal_one] at hh
  have he := (discrepancy W n).2.2 J
  have hy := he.trans (add_le_add (volume_later W n J hj) le_rfl)
  refine (hh.trans (mul_le_mul' (err_part W h) hy)).trans ?_
  rw [mul_add,tailloss]
  apply add_le_add
  · apply le_of_eq; ac_rfl
  · rw [←mul_assoc]
    apply mul_le_mul_right'
    have hnn : 0 ≤ 2 * ratioCost W.G W.C W.ξ * volume.real D.box :=
      mul_nonneg (mul_nonneg (by norm_num) (ratioCost_nn W.G W.ctrl)) measureReal_nonneg
    have hz : 2*Cost W.F W.H W.γ ≤ errorConst W := le_add_of_nonneg_left hnn
    have ha := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hz W.room.1.1)
      (pow_nonneg W.hg J)
    rw [mul_assoc (2:ℝ),mul_assoc (2:ℝ)] at ha
    have hb := ENNReal.ofReal_le_ofReal ha
    rwa [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat] at hb

end MAIS.CoinLine.Parity.History

