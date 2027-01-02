module

public import LogRank.IrisMarked

/-! Positive comparison of marked powers with an additive spectral tail. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Iris

open Finset Matrix Jet Compression Moment Square Square.Fast Brook
open scoped Classical
variable {I : Type} [Fintype I] {d n : ℕ}
    {A B S : Matrix I I ℝ} {c b ε : ℝ}

open Mica

theorem response_cover (ha : A.PosSemidef) (hb : B.PosSemidef)
    (h : ((2:ℝ) • (1 : Matrix I I ℝ) - A).PosSemidef)
    (hc : 1 ≤ c) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hu : (c • A + ε • (1 : Matrix I I ℝ) - B).PosSemidef)
    (p : Packet I) (d : ℕ) (v : I → ℝ) :
    response d p B v ≤ c^d * response d p A v +
      (d*ε) * (d * (2*c+1)^d * en v * upper d 0 p) := by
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
  have hp := response_gap hX hY hS he hxy hys hg p d v
  have ht := hp.trans (mul_le_mul_of_nonneg_left (response_upper hs p d v)
    (by positivity : 0 ≤ d*ε))
  apply (response_mono hb hY hu p d v).trans
  rw [add_comm]
  exact (sub_le_iff_le_add.mp ht).trans (add_le_add le_rfl (response_scale ha hc p d v))

end LogRank.Iris
