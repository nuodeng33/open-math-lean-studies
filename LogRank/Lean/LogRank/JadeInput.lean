module

public import LogRank.RillTransfer

/-! Separate the original square observations from the later choice of a coefficient vector. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jade

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Brook Square.Fast.Sobolev
variable {Z : Type} [Fintype Z] {d k n s j N m : ℕ}
    {f u v : Coef Z d} {P H B C : Op Z d} {R L X η ξ t : ℝ}


structure Input (m k : ℕ) (L η ξ : ℝ) (f : Coef Z d) (P : Op Z d) : Prop where
  power : 1 ≤ m
  pos : 1 ≤ k
  order : k+k = d
  short : DegreeLE f k
  zero : f (empty Z d) = 0
  damped : en (dilate ((d:ℝ)*L) f) ≤ 1
  scale : (2:ℝ)^6400 ≤ L
  room : 2^400*((m:ℝ)+1)^6 ≤ L
  length : (d:ℝ) ≤ L^(m+1)
  price : 0 < η
  fee : 0 < ξ
  pay : (4^d*η)^(2*m-1) ≤ ξ^m
  shrink : Contractive P
  empty_row : ∀ i, P (empty Z d) i = 0
  obs : ∀ a, 1 ≤ a → a ≤ d → ∀ A : Op Z d, Contractive A →
    L^(2*a) * en (read (P*A) (concat f f) a) ≤ η^2*(1+Angle.mass A)

structure Target (P : Op Z d) (η : ℝ) (u : Coef Z d) : Prop where
  small : en u ≤ 1
  symm : central u
  close : Cost (hankel u - P*hankel u) (η^2)

def scale (d : ℕ) (ξ : ℝ) := (2:ℝ)^(12*d) * √(4 * (2^(31*d)*ξ))

theorem scale_nn (d : ℕ) (ξ : ℝ) : 0 ≤ scale d ξ := by unfold scale; positivity

theorem Input.one (a : Input m k L η ξ f P) : 1 ≤ L :=
  (one_le_pow₀ (by norm_num)).trans a.scale

theorem Input.length_pos (a : Input m k L η ξ f P) : 1 ≤ d := by
  have := a.pos
  have := a.order
  omega

end LogRank.Jade
