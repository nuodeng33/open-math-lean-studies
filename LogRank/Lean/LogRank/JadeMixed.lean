module

public import LogRank.JadeWord

/-! Each slot may choose its own vector in the same subspace. The bound is independent of its dimension and of the original inverse cost. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jade

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Brook Square.Fast.Sobolev
variable {Z : Type} [Fintype Z] {d k n s j N m : ℕ}
    {f u v : Coef Z d} {P H B C : Op Z d} {R L X η ξ t : ℝ}


theorem Input.mixed (a : Input m k L η ξ f P) (h : Suits P η H)
    (hs : 1 ≤ s) (hs' : s ≤ d) (x : Fin s → Coef Z d) (hx : ∀ i, en (x i) ≤ 1) :
    L^(2*s) * evaluate (down Z d * H) f x ^ 2 ≤ 40^s * 32 * Jade.scale d ξ := by
  obtain ⟨v,hv,hmax⟩ := peak (down Z d * H) f hs
  obtain ⟨ht,hu,hz⟩ := h v hv
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) (hmax x hx) 2
  rw [sq_abs,sq_abs,← mulVec_mulVec] at h₁
  apply le_trans _ (a.spike_bound ht hu hz hs hs')
  apply mul_le_mul_of_nonneg_left _ (by rw [pow_mul]; positivity)
  apply h₁.trans
  rw [en_sum]
  exact single_le_sum (f := fun i => (read _ f s i)^2) (fun _ _ => sq_nonneg _) (mem_univ _)

theorem Input.mixed_range (a : Input m k L η ξ f P) {ε r : ℝ} (hu : central u)
    (hp : Cost (hankel u - P*hankel u) (ε^2)) (he : kernel u * C = H)
    (hh : Contractive H) (hc : Cost C (r^2))
    (hr : ε^2 * ((d:ℝ)+1) * ((4^d)^2*r^2) ≤ η^2)
    (hs : 1 ≤ s) (hs' : s ≤ d) (x : Fin s → Coef Z d) (hx : ∀ i, en (x i) ≤ 1) :
    L^(2*s) * evaluate (down Z d * H) f x ^ 2 ≤ 40^s * 32 * Jade.scale d ξ :=
  a.mixed (suits hu hp he hh hc hr) hs hs' x hx

end LogRank.Jade
