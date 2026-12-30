module

public import LogRank.ArcCoupleStep

/-! Fourth-moment estimates transfer to the joint tests without
a dependence on the total degree in the per-mark cost. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Equiv Finset Real Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {Z : Type} [Fintype Z] {d k h : ℕ} {H G J : Op Z d} {B : Bi Z d}
    {f : Coef Z d} {r u C X : ℝ}


theorem couple_bound (hG : Gᵀ = G) (gG : G*G = G) (hJ : Jᵀ = J)
    (gJ : J*J = J) (hg : G*J = G) (hz : ∀ i, H (empty Z d) i = 0)
    (hf : DegreeLE f k) (hk : k+k = d)
    (hC : 1 ≤ C) (hr : (2:ℝ)^16*C*(d:ℝ)^3 ≤ r^2)
    (hx : ∀ h, 1 ≤ h → h ≤ k → ∀ u : ℝ, 1 ≤ u → u^2*h ≤ (d:ℝ) →
      ((d:ℝ)^2*r^4)^h * four d (strokes r (stem Z d * patch G J u) H f (k-h) h) ≤ C^h*X)
    (hp : 1 ≤ h) (hh : h ≤ k) (hu : 1 ≤ u) (hd : u^2*h ≤ (d:ℝ)) :
    ((d:ℝ)^2*r^4)^h * four d (strokes r (bundle Z d * dial G J u) H f (k-h) h) ≤
      (16*C)^h * X := by
  exact Swap.switch
    (M := fun t => bundle Z d * dial G J t) (Q := fun t => stem Z d * patch G J t)
    (fun _ _ => Swap.bundle_zero _ _ _) (fun _ _ => read_stem_zero _)
    (Swap.dial_rate hG gG hJ gJ hg) (Swap.patch_rate hG gG hJ gJ hg _)
    (fun _ => Swap.bundle_step hG gG hJ gJ hg) hz hf hk hC hr hx h hp hh u hu hd

theorem swap_couple_bound (hG : Gᵀ = G) (gG : G*G = G) (hJ : Jᵀ = J)
    (gJ : J*J = J) (hg : G*J = G) (he : J*B=J*B*kronecker J J)
    (hc : Cost B 16) (hz : ∀ i, H (empty Z d) i = 0)
    (hf : DegreeLE f k) (hk : k+k = d)
    (hC : 1 ≤ C) (hr : (2:ℝ)^20*C*(d:ℝ)^3 ≤ r^2)
    (hx : ∀ h, 1 ≤ h → h ≤ k → ∀ u : ℝ, 1 ≤ u → u^2*h ≤ (d:ℝ) →
      ((d:ℝ)^2*r^4)^h * four d (strokes r (bent B * patch G J u) H f (k-h) h) ≤ C^h*X)
    (hp : 1 ≤ h) (hh : h ≤ k) (hu : 1 ≤ u) (hd : u^2*h ≤ (d:ℝ)) :
    ((d:ℝ)^2*r^4)^h * four d (strokes r (bundle Z d * dial G J u) H f (k-h) h) ≤
      (256*C)^h * X := by
  have hc' : 1 ≤ 16*C := by linarith
  have h₁ : (2:ℝ)^16*C*(d:ℝ)^3 ≤ r^2 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by norm_num : (2:ℝ)^16 ≤ 2^20) (zero_le_one.trans hC)) (by positivity)).trans hr
  have h₂ : (2:ℝ)^16*(16*C)*(d:ℝ)^3 ≤ r^2 := by
    apply le_trans _ hr
    exact le_of_eq (by ring)
  rw [show 256*C=16*(16*C) by ring]
  exact couple_bound hG gG hJ gJ hg hz hf hk hc' h₂ (fun _ hp' hh' _ hu' hd' =>
    swap_bound hG gG hJ gJ hg he hc hz hf hk hC h₁ hx hp' hh' hu' hd') hp hh hu hd

end LogRank.Square.Fast.Arc
