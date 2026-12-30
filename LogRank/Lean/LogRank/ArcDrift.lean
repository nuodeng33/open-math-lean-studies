module

public import LogRank.ArcSwap
public import LogRank.ArcBand
public import LogRank.ArcTransport
public import LogRank.ArcDeficit

/-! Transfer marked costs to the correct evaluation at each spectral level. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
variable {Z : Type} [Fintype Z] {d k h s n m j N : ℕ}
    {f v : Coef Z d} {t r δ η X A ρ : ℝ} {L u ξ : ℝ} {P : Op Z d}


def viewAt (v : Coef Z d) (N j : ℕ) := bent (bandMix v N j) * G v N j

def Large (d : ℕ) (r : ℝ) : Prop := (2:ℝ)^128*(d:ℝ)^3 ≤ r^2

theorem Large.take (hr : Large d r) {a : ℝ} (ha : a ≤ (2:ℝ)^128) :
    a*(d:ℝ)^3 ≤ r^2 := (mul_le_mul_of_nonneg_right ha (by positivity)).trans hr

theorem drift (hjm : j ≤ m) (hf : DegreeLE f k) (hk : k+k=d)
    (hr : 0 < r) (hbig : Large d r) (v : Coef Z d) (N : ℕ)
    (hp : 1 ≤ h) (hh : h ≤ k) (hu : 1 ≤ u) (hd : u^2*h ≤ (d:ℝ)) :
    ((d:ℝ)^2*r^4)^h *
      four d (strokes r (stem Z d * patch (G v N j) (G v N m) u)
        (viewAt v N j) f (k-h) h) ≤
        ((2:ℝ)^36)^h * energy r (viewAt v N m) f k d := by
  have hG := G_symm v N j
  have gG := G_sq v N j
  have hJ := G_symm v N m
  have gJ := G_sq v N m
  have hg := G_nested' v N hjm
  apply transport hG gG hJ gJ hg hf hh hp hk hr (hbig.take (by norm_num)) hu hd
    (sqMean_nn _)
  intro l hl hl' b hb hb'
  have ht := bandMix_cost v N m
  norm_num at ht
  rw [show (65536:ℝ)=16*4096 by norm_num]
  exact swap_bound hG gG hJ gJ hg (bandMix_support v N m) ht (read_bent_zero _ _) hf hk
    (by norm_num : (1:ℝ) ≤ 4096) (hbig.take (by norm_num))
    (fun _ _ hl _ _ hu => weighted_mark r (bent (bandMix v N m)) f hl hk hu hG gG hJ gJ hg)
    hl hl' hb hb'

end LogRank.Square.Fast.Arc
