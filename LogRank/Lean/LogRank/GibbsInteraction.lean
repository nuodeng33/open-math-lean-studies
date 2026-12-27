module

public import LogRank.GibbsVariance

/-! The part of a Boolean table orthogonal to the two additive
input effects. A balanced mixed derivative is compared to this
energy under a product law. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

open Finset
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {W : X → Y → ℝ} {f : X → Y → Bool} {b : Bool} {p : X → ℝ} {q : Y → ℝ}
    {a H : ℕ} {e : ℝ}

def interaction (W : X → Y → ℝ) (p : X → ℝ) (q : Y → ℝ) :=
  let t := expectation W p q
  t*(1-t) - (variation W p q + variation (Function.swap W) q p)

def difference (W : X → Y → ℝ) (p : X → ℝ) (q : Y → ℝ) (u : X → ℝ) (v : Y → ℝ) :=
  expectation W u q + expectation W p v - expectation W p q - expectation W u v

theorem Quiet.kept (h : Quiet f b e a p q) (ha : 512 ≤ a) :
    e ≤ 8*interaction (bad f b) p q := by
  have hu := h.best.variation_bound h.pos
  have hx : Opt (gain (Function.swap f) b e a) q p := h.best.swap
  have hv : (a:ℝ)*variation (Function.swap (bad f b)) q p ≤ 8*e*(div q+1) :=
    hx.variation_bound h.pos
  have hp : (512:ℝ) ≤ a := by exact_mod_cast ha
  have he := h.pos
  have hs : variation (bad f b) p q + variation (Function.swap (bad f b)) q p ≤ e/8 := by
    apply le_of_mul_le_mul_left _ (by linarith : 0 < (a:ℝ))
    linarith only [hu,hv,mul_le_mul_of_nonneg_left h.paid he.le,
      mul_le_mul_of_nonneg_right hp he.le,he]
  have hn : e/2 ≤ expectation (bad f b) p q := by linarith only [h.rates.1]
  have hh : 1/2 ≤ 1-expectation (bad f b) p q := by linarith only [h.half,h.rates.2]
  have ht := mul_le_mul hn hh (by norm_num) (by linarith only [he,hn])
  unfold interaction
  linarith only [ht,hs]

theorem Quiet.ratio (h : Quiet f b e a p q) (ha : 512 ≤ a) (hv : 64*H ≤ a)
    {u : X → ℝ} {v : Y → ℝ} (hu : Law u) (hw : Law v) :
    H*difference (bad f b) p q u v ≤
      interaction (bad f b) p q*(relative u p+relative v q) := by
  have hs := h.kept ha
  have hp := add_nonneg (hu.relative_nonneg h.best.left h.rows)
    (hw.relative_nonneg h.best.right h.cols)
  have hy := h.pos
  rcases le_total (difference (bad f b) p q u v) 0 with hd|hd
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hd).trans
      (mul_nonneg (by linarith only [hs,hy]) hp)
  have hh := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hv) hd
  push_cast at hh
  unfold difference at *
  linarith only [hh,h.control u v hu hw,mul_le_mul_of_nonneg_right hs hp]

end LogRank.Signal
