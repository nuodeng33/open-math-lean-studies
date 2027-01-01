import ConeActionCert

namespace ConeAction

open MvPolynomial

variable {I J R K : Type*} [Field K] [CommRing R] [Fintype J]
    {P Q : J → MvPolynomial I K} {D t δ : ℝ} {A : I → ℝ} {B : J → ℝ}
    {v : AddValuation R (WithTop ℝ)} {b : I → R} {f : K →+* R}

theorem use_certificate (h : ∑ j, Q j * P j = 1) (hd : covers A B Q D)
    (hf : ∀ k, lower v 0 (f k)) (hb : ∀ i, lower v (-(t * A i)) (b i))
    (ht : 0 ≤ t) (hp : ∀ j, lower v (δ - t * B j) ((eval₂Hom f b) (P j))) :
    δ ≤ t * D := by
  have he : ∑ j, ((eval₂Hom f b) (Q j)) * ((eval₂Hom f b) (P j)) = 1 := by
    simpa only [map_sum, map_mul, map_one] using congrArg (eval₂Hom f b) h
  have hu : lower v (δ - t * D) 1 := by
    rw [← he]
    apply sum_bound
    intro j _
    have ha : ∀ d ∈ (Q j).support, mass A d ≤ D - B j := by
      intro d hmem
      linarith [hd j d hmem]
    apply weaken (mult (poly_lower hf hb ht (Q j) ha) (hp j))
    linarith only
  exact sub_nonpos.mp (unit_limit hu)

theorem required (h : ∑ j, Q j * P j = 1) (hd : covers A B Q D)
    (hf : ∀ k, lower v 0 (f k)) (hb : ∀ i, lower v (-(t * A i)) (b i))
    (ht : 0 ≤ t) [TopologicalSpace R] {S : J → Type*} (g : ∀ j, S j → R)
    (hc : ∀ a : ℝ, IsClosed {z | lower v a z})
    (hs : ∀ j, HasSum (g j) (-((eval₂Hom f b) (P j))))
    (hg : ∀ j i, lower v (δ - t * B j) (g j i)) : δ ≤ t * D := by
  apply use_certificate h hd hf hb ht
  intro j
  have hl := series_bound (v := v) (hs j) (hc _) (hg j)
  simpa only [lower, AddValuation.map_neg] using hl

theorem threshold {D t γ : ℝ} (hp : 0 < D) (hg : 0 < γ) (h : (1 - t) * γ ≤ t * D) :
    γ / (D + γ) ≤ t := by
  apply (div_le_iff₀ (add_pos hp hg)).mpr
  linarith

end ConeAction
