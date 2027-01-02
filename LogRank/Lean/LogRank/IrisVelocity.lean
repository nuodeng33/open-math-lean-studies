module

public import LogRank.IrisMotion

/-! Only the field velocity enters the equation for the missing part of the original mark. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Iris

open Finset Matrix Jet Compression Moment Square Square.Fast Brook
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J]
    {R : Type} [CommRing R] [Algebra ℝ R] {P : Ideal R}
    {d n : ℕ} {r α : ℝ} {L : R →ₗ[ℝ] ℝ} {x : I → R}
variable {M : Matrix I (I × I) ℝ} {w v : I → ℝ}
variable {t : ℝ} {w₀ v₀ : ℝ → I → ℝ} {b a : I → ℝ}
variable [FiniteDimensional ℝ R]

theorem residue_motion (hd : 0 < d) (hp : P^(d+1) = ⊥) (hm : Law M)
    (hx : Deep P 1 x) (hr : r ≠ 0) (hn : ∀ i, v₀ t i ≠ 0)
    (hw : ∀ i, HasDerivAt (fun s => w₀ s i) ((b*w₀ t) i) t)
    (hv : ∀ i, HasDerivAt (fun s => v₀ s i) ((a*v₀ t) i) t)
    (L : R →ₗ[ℝ] ℝ) (i : I) :
    Tangent (fun s => residue d L r x M (w₀ s) (v₀ s) i)
      (driver M d r (w₀ t) (v₀ t) b a (residue d L r x M (w₀ t) (v₀ t) i) -
        surge M d r (w₀ t) (v₀ t) b (picture M d r (w₀ t) (v₀ t) x L) i) t := by
  have hy := hx.chart_pos M d (w₀ t)
  have ht := (chart_drift hd hp hm hx hw).series_of hm hy
    ((hy.tint_of b).resolve_of M d _ _) hd hp
  have hc : Tangent (fun s => series M d (chart M d (w₀ s) x))
      (speed M d (w₀ t) b (chart M d (w₀ t) x)) t := ht
  have hz := (Tangent.const (t := t) ((r • x) i)).sub ((hc.scale r).coord i)
  rw [zero_sub] at hz
  have he := marked_motion hd hp hm hx hr hn hw hv L hz
  have hneg (u : R) :
      moved d L r x M (w₀ t) (v₀ t) (-u) = -moved d L r x M (w₀ t) (v₀ t) u := by
    rw [moved_show,moved_show]
    exact map_neg (display ..) _
  rw [hneg,neg_add_eq_sub] at he
  rw [picture,surge_display hy hp hr hn]
  rw [← moved_show]
  exact he

theorem slot_motion (hd : 0 < d) (hp : P^(d+1) = ⊥) (hm : Law M)
    (hx : Deep P 1 x) (hr : r ≠ 0) (hn : ∀ i, v₀ t i ≠ 0)
    (hw : ∀ i, HasDerivAt (fun s => w₀ s i) ((b*w₀ t) i) t)
    (hv : ∀ i, HasDerivAt (fun s => v₀ s i) ((a*v₀ t) i) t)
    (L : R →ₗ[ℝ] ℝ) (z : R) :
    Tangent (fun s => moved d L r x M (w₀ s) (v₀ s) z)
      (driver M d r (w₀ t) (v₀ t) b a (moved d L r x M (w₀ t) (v₀ t) z)) t := by
  have he := marked_motion hd hp hm hx hr hn hw hv L (Tangent.const z)
  rw [moved_show _ _ _ _ _ _ _ 0,showAt_zero,zero_add] at he
  exact he

end LogRank.Iris
