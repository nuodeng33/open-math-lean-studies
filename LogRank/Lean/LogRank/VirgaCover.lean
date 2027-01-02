module

public import LogRank.Iris
public import LogRank.NimbusRank

/-! Comparison for ordinary packet energies in the presence of a terminal tail. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Virga

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Brook Square.Fast.Sobolev
open Iris Mica
variable {Z I T : Type} [Fintype Z] [Fintype I] [Fintype T] {d h k K s n N N₀ j m l : ℕ}
    {u g : Coef Z h} {P : Op Z h} {A B : Matrix (Key Z h) I ℝ}
    {a b ρ ε δ t α μ η ξ κ₀ κ₁ : ℝ} {times : T → ℝ}
    {old F : T → Op Z h} {z : Fin n → Ray u N₀ j}

section
variable {A B S : Matrix I I ℝ} {c : ℝ}

theorem score_cover (ha : A.PosSemidef) (hb : B.PosSemidef)
    (h : ((2:ℝ) • (1 : Matrix I I ℝ) - A).PosSemidef)
    (hc : 1 ≤ c) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hu : (c • A + ε • (1 : Matrix I I ℝ) - B).PosSemidef)
    (p : Packet I) (d : ℕ) :
    Mica.score d 0 p B ≤ c^d * Mica.score d 0 p A +
      (d*ε) * ((2*c+1)^d * Mica.score d 0 p 1) := by
  let X : Matrix I I ℝ := c • A
  let Y := X + ε • (1 : Matrix I I ℝ)
  let S := (2*c+1) • (1 : Matrix I I ℝ)
  have hc₀ : 0 ≤ c := zero_le_one.trans hc
  have hs : 1 ≤ 2*c+1 := by linarith
  have hX : X.PosSemidef := ha.smul hc₀
  have hY : Y.PosSemidef := hX.add (PosSemidef.one.smul he)
  have hS : S.PosSemidef := PosSemidef.one.smul (zero_le_one.trans hs)
  have hxy : (Y-X).PosSemidef := by
    rw [show Y-X = ε • (1 : Matrix I I ℝ) by unfold Y; abel]
    exact PosSemidef.one.smul he
  have hys : (S-Y).PosSemidef := by
    rw [show S-Y = c • ((2:ℝ) • (1 : Matrix I I ℝ) - A) +
      (1-ε) • (1 : Matrix I I ℝ) by unfold Y X S; module]
    exact (h.smul hc₀).add (PosSemidef.one.smul (sub_nonneg.mpr he'))
  have hg : (ε • S - (Y-X)).PosSemidef := by
    rw [show ε • S - (Y-X) = (2*c*ε) • (1 : Matrix I I ℝ) by unfold S Y; module]
    exact PosSemidef.one.smul (by positivity : 0 ≤ 2*c*ε)
  have hp := score_gap hX hY hS he hxy hys hg p d 0
  have ht := hp.trans (mul_le_mul_of_nonneg_left (score_scale PosSemidef.one hs p d)
    (by positivity : 0 ≤ d*ε))
  apply (score_mono hb hY hu p d 0).trans
  rw [add_comm]
  exact (sub_le_iff_le_add.mp ht).trans (add_le_add le_rfl (score_scale ha hc p d))

end

end LogRank.Virga
