module

public import LogRank.ArcSwapPatch

/-! Marked fourth-moment bounds transfer from the corrected slot to the
original one, with a fixed price for each marked position. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Equiv Finset Real Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {Z : Type} [Fintype Z] {d k h : ℕ} {H G J : Op Z d} {B : Bi Z d}
    {f : Coef Z d} {r u C X : ℝ}


theorem swap_bound (hG : Gᵀ = G) (gG : G*G = G) (hJ : Jᵀ = J)
    (gJ : J*J = J) (hg : G*J = G) (he : J*B=J*B*kronecker J J)
    (hc : Cost B 16) (hz : ∀ i, H (empty Z d) i = 0)
    (hf : DegreeLE f k) (hk : k+k = d)
    (hC : 1 ≤ C) (hr : (2:ℝ)^16*C*(d:ℝ)^3 ≤ r^2)
    (hx : ∀ h, 1 ≤ h → h ≤ k → ∀ u : ℝ, 1 ≤ u → u^2*h ≤ (d:ℝ) →
      ((d:ℝ)^2*r^4)^h * four d (strokes r (bent B * patch G J u) H f (k-h) h) ≤ C^h*X)
    (hp : 1 ≤ h) (hh : h ≤ k) (hu : 1 ≤ u) (hd : u^2*h ≤ (d:ℝ)) :
    ((d:ℝ)^2*r^4)^h * four d (strokes r (stem Z d * patch G J u) H f (k-h) h) ≤
      (16*C)^h * X := by
  exact Swap.switch
    (M := fun t => stem Z d * patch G J t) (Q := fun t => bent B * patch G J t)
    (fun _ _ => read_stem_zero _) (fun _ _ => read_bent_zero _ _)
    (Swap.patch_rate hG gG hJ gJ hg _) (Swap.patch_rate hG gG hJ gJ hg _)
    (fun _ => Swap.single_step hG gG hJ gJ hg he hc) hz hf hk hC hr hx h hp hh u hu hd

end LogRank.Square.Fast.Arc
