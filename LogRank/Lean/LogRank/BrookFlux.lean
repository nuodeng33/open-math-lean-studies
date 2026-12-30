module

public import LogRank.BrookPlugDual

/-! Separate changes of scale, input and readout on the transformed field. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
variable {I J : Type} [Fintype I] [Fintype J] {R : Type} [CommRing R] [Algebra ℝ R]
    {d k m n : ℕ} {t : ℝ} {P : Ideal R} {x y : I → R} {M : Matrix I (I × I) ℝ}


def picture (M : Matrix I (I × I) ℝ) (d : ℕ) (r : ℝ) (w v : I → ℝ)
    (x : I → R) (L : R →ₗ[ℝ] ℝ) : FieldOf I :=
  showAt d L (tone r v (chart M d w x)) 1

variable [FiniteDimensional ℝ R] {r : ℝ}

theorem drift_picture (hd : 0 < d) (hp : P^(d+1) = ⊥)
    (hm : Law M) (hx : Deep P 1 x) {w σ : ℝ → I → ℝ} {b a : I → ℝ}
    (hw : ∀ i, HasDerivAt (fun s => w s i) ((b*w t) i) t)
    (hv : ∀ i, HasDerivAt (fun s => σ s i) ((a*σ t) i) t)
    (hr : r ≠ 0) (hσ : ∀ i, σ t i ≠ 0)
    {L : ℝ → R →ₗ[ℝ] ℝ} {L' : R →ₗ[ℝ] ℝ} (hL : Tangent L L' t) :
    Tangent (fun s => picture M d r (w s) (σ s) x (L s))
      (picture M d r (w t) (σ t) x L' +
        driver M d r (w t) (σ t) b a (picture M d r (w t) (σ t) x (L t))) t := by
  have hy := hx.chart_pos M d (w t)
  have he := ((chart_drift hd hp hm hx hw).tint_of hv).scale r
  rw [smul_add] at he
  rw [picture,picture,driver_display hy hp hr hσ]
  apply showAt_tangent hL he hp (hy.tone r _)
  exact (hy.tone r _).add (((hy.tint_of b).resolve_of M d _ _).tone r _)

theorem input_picture (hd : 0 < d) (hp : P^(d+1) = ⊥)
    (hm : Law M) {X : ℝ → I → R} (hx : ∀ s, Deep P 1 (X s))
    (ht : Tangent X y t) (hy : Deep P 1 y) (hr : r ≠ 0)
    (w : I → ℝ) {v : I → ℝ} (hv : ∀ i, v i ≠ 0) (L : R →ₗ[ℝ] ℝ) :
    Tangent (fun s => picture M d r w v (X s) L)
      (fire M d w (nozzle r v) v (fun i =>
        showAt d L (tone r v (chart M d w (X t))) ((r • tint w y) i))) t := by
  have ha : ∀ i, HasDerivAt (fun _ : ℝ => w i) (((0 : I → ℝ)*w) i) t := by
    intro i
    simp only [zero_mul,Pi.zero_apply]
    exact hasDerivAt_const _ _
  obtain ⟨z,hz,hz',he⟩ := chart_tangent hd hp hm ht
    (u := fun _ => w) ha hx hy
  have h₀ : tint (0:I → ℝ) (chart M d w (X t)) = 0 := by funext i; simp [tint]
  rw [h₀,zero_add] at he
  have hu := (hx t).chart_pos M d w
  have hb : Tangent (fun s => tone r v (chart M d w (X s))) (tone r v z) t :=
    Tangent.of_pi fun i => ((hz.coord i).scale (v i)).scale r
  have hs := showAt_tangent (Tangent.const L) hb hp (hu.tone _ _) (hz'.tone _ _) 1
  rw [showAt_zero_test,zero_add] at hs
  rw [fire_display hu hp hr hv,← he.unique (resolve_rule M w hu hp _) hp hu]
  exact hs

end LogRank.Square.Fast.Brook
